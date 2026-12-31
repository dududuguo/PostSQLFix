import PostSQLFix
import Proofs.Gate
import Proofs.Run

/-! Runtime Invariant 1, history theorems T1–T4 and the K1 targets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Proofs
open PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable [DecidableEq Key] [DecidableEq Op]
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)

/-! ### Trace-level invariants -/

theorem trace_wf {K : Nat} {c d : Cursor Q Key} {es : List (Event Q Key Op Hint)}
    (h : Trace E S K c es d) (hwf : WF E c.state) : WF E d.state ∧ c.state.H ⊆ d.state.H := by
  induction h with
  | nil c => exact ⟨hwf, subset_rfl⟩
  | cons hs _ ih =>
    obtain ⟨hwf', -, hsub⟩ := stepPreserves E S _ _ _ _ hwf hs
    obtain ⟨hwf'', hsub'⟩ := ih hwf'
    exact ⟨hwf'', hsub.trans hsub'⟩

theorem step_VH {K : Nat} {c d : Cursor Q Key} {e : Event Q Key Op Hint}
    (h : Step E S K c e d) :
    (Disjoint c.state.V c.state.H → Disjoint d.state.V d.state.H) ∧
      c.state.H ⊆ d.state.H ∧ c.state.V ⊆ d.state.V ∪ d.state.H := by
  cases h with
  | reject => exact ⟨id, subset_rfl, Finset.subset_union_left⟩
  | accept t hh w L hen ha hlt hd =>
    refine ⟨fun _ => ?_, Finset.subset_union_left, ?_⟩
    · rw [Finset.disjoint_union_right]; exact ⟨hd, Finset.disjoint_sdiff⟩
    · intro x hx
      by_cases hxw : x ∈ w
      · exact Finset.mem_union_left _ hxw
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hxw⟩))

theorem trace_VH {K : Nat} {c d : Cursor Q Key} {es : List (Event Q Key Op Hint)}
    (h : Trace E S K c es d) :
    (Disjoint c.state.V c.state.H → Disjoint d.state.V d.state.H) ∧
      c.state.H ⊆ d.state.H ∧ c.state.V ∪ c.state.H ⊆ d.state.V ∪ d.state.H := by
  induction h with
  | nil c => exact ⟨id, subset_rfl, subset_rfl⟩
  | cons hs _ ih =>
    obtain ⟨d1, h1, v1⟩ := step_VH E S hs
    obtain ⟨d2, h2, v2⟩ := ih
    refine ⟨d2 ∘ d1, h1.trans h2, ?_⟩
    refine Finset.union_subset ?_ (h1.trans (Finset.subset_union_right.trans v2))
    exact v1.trans (Finset.union_subset_union subset_rfl subset_rfl |>.trans v2)

/-! ### T1 history exactness -/

theorem trace_history {K : Nat} {c d : Cursor Q Key} {es : List (Event Q Key Op Hint)}
    (h : Trace E S K c es d) :
    ∀ acc : Finset Key, c.state.H = acc \ c.state.V → c.state.V ⊆ acc →
      d.state.H = seen acc es \ d.state.V ∧ d.state.V ⊆ seen acc es := by
  induction h with
  | nil c => intro acc hH hV; exact ⟨by simpa [seen] using hH, by simpa [seen] using hV⟩
  | @cons c0 d0 f0 e0 es0 hs _ ih =>
    intro acc hH hV
    cases hs with
    | reject r why hen =>
      simpa [seen] using ih acc hH hV
    | accept t hh w L hen ha hlt hd =>
      simp only [seen]
      apply ih
      · simp only
        rw [hH] at hd ⊢
        ext x
        have h1 : x ∈ w → x ∉ acc \ c0.state.V := fun hx => Finset.disjoint_left.1 hd hx
        have h2 : x ∈ c0.state.V → x ∈ acc := fun hx => hV hx
        simp only [Finset.mem_union, Finset.mem_sdiff] at h1 h2 ⊢
        tauto
      · exact Finset.subset_union_right

theorem t1 : T1 E S := by
  intro K q v es d hq h
  have hH := trace_history E S h v (by simp [init]) (by simp [init])
  refine ⟨hH.1, ?_⟩
  rw [hH.1]
  exact Finset.sdiff_disjoint

/-! ### T2 occurrence interval -/

theorem t2 : T2 E S := by
  intro K a b c xs ys k hwf hab hbc hka hkc
  obtain ⟨dab, -, vab⟩ := trace_VH E S hab
  obtain ⟨dbc, hbcH, -⟩ := trace_VH E S hbc
  have hb : k ∈ b.state.V ∪ b.state.H := vab (Finset.mem_union_left _ hka)
  rcases Finset.mem_union.1 hb with hbV | hbH
  · exact hbV
  · exfalso
    have hdc := dbc (dab hwf.2)
    exact Finset.disjoint_left.1 hdc hkc (hbcH hbH)

/-! ### T3 progress accounting -/

theorem t3 : T3 E S := by
  intro K c e d h hacc
  cases h with
  | reject r why hen =>
    obtain ⟨L, s, hs⟩ := hacc
    simp at hs
  | accept t hh w L hen ha hlt =>
    simp only
    have e1 := Finset.card_sdiff_add_card_inter w c.state.V
    have e2 := Finset.card_sdiff_add_card_inter c.state.V w
    rw [Finset.inter_comm] at e2
    omega

/-! ### T4 frame preservation -/

theorem t4 {Pos Val : Type} (B : Slots Q Op Pos Val) : T4 E S B := by
  intro hslot K c es d p h hprot
  induction h with
  | nil c => rfl
  | cons hs _ ih =>
    rename_i c' d' f' e' es'
    have hnext := step_next E S hs
    obtain ⟨hhead, hrest⟩ := hprot
    rw [hnext] at hrest
    rw [ih hrest]
    cases hs with
    | reject => rfl
    | accept t hh w L hen ha hlt hd hne hauth hloc =>
      exact (hslot _ _ _ hloc).2 p hhead

/-! ### Runtime Invariant 1 -/

theorem execution_safe (hP2 : P2 E S) {K : Nat} {c d : Cursor Q Key}
    {es : List (Event Q Key Op Hint)} (hwf : WF E c.state) (h : Execution E K c es d) :
    Trace E S K c es d ∧ WF E d.state ∧ c.state.H ⊆ d.state.H := by
  have ht := execution_trace E S (fun q t L hp => hP2 q t L hp) h
  exact ⟨ht, trace_wf E S ht hwf⟩

theorem runtime1 : Runtime1 E S := by
  intro hP2
  refine ⟨?_, fun K c es d hwf h => execution_safe E S hP2 hwf h, t1 E S, t2 E S, t3 E S⟩
  intro K q v P z hq hz
  obtain ⟨z', hz', hex, -⟩ := run_spec E K q v P hq
  rw [hz] at hz'
  cases hz'
  exact hex

theorem runtime1Frame {Pos Val : Type} (B : Slots Q Op Pos Val) : Runtime1Frame E S B := by
  intro hP2 hslot K c es d p hwf h hprot
  exact t4 E S B hslot K c es d p (execution_safe E S hP2 hwf h).1 hprot

/-! ### K1 -/

theorem k1a : K1a E S := by
  intro K q v P hP2 hq
  obtain ⟨z, hz, hex, hfol, hterm⟩ := run_spec E K q v P hq
  have hwf0 : WF E (init q v).state := ⟨hq, by simp [init]⟩
  obtain ⟨ht, hwf, -⟩ := execution_safe E S hP2 hwf0 hex
  obtain ⟨b1, b2⟩ := traceBound E S K _ _ _ ht
  refine ⟨z, hz, ht, hfol, hterm, hwf, ?_, ?_⟩
  · simpa [fuel, init] using b1
  · simpa [init] using b2

theorem k1b : K1b E S := by
  intro K q v P z hP2 hA1 hq hz htag o hobl
  obtain ⟨z', hz', -, -, hterm, hwf, -⟩ := k1a E S K q v P hP2 hq
  rw [hz] at hz'
  cases hz'
  have hV : z.last.state.V = ∅ := by
    rcases hterm with ⟨-, hV⟩ | ⟨htag', -⟩
    · exact hV
    · rw [htag] at htag'; cases htag'
  by_contra hn
  have := hA1 _ _ o hwf.1 hobl hn
  rw [hV] at this
  simp at this

theorem k1c : K1c E := by
  intro K q v P t h L hK hq hv hP ht hL hpass
  have hvpos : 0 < v.card := Finset.card_pos.2 hv
  obtain ⟨L', hg⟩ := gate_accepts_of E (s := (init q v).state) ht
    (by simpa [init] using hvpos) (by simp [init]) ⟨L, hL, hpass⟩
  simp only [init, Finset.empty_union, Finset.sdiff_empty] at hg
  obtain ⟨m, hm⟩ : ∃ m, K * v.card = m + 1 :=
    ⟨K * v.card - 1, by have := Nat.mul_pos hK hvpos; omega⟩
  have hv0 : v.card ≠ 0 := by omega
  refine ⟨drive E K P (K * v.card) (init q v) [], by simp [run, hq], ?_⟩
  have hP' : P ⟨⟨q, v, ∅⟩, 0⟩ [] = .candidate t h := hP
  rw [hm]
  cases m <;>
    simp [drive, init, hv0, Nat.not_le.2 hK, advance, hP', hg, recordedNext]

/-! ### Optional exactness and entity targets -/

theorem gateExact : GateExact E S := by
  intro hP2 hSC s t h _
  constructor
  · rintro ⟨L, next, hg⟩
    obtain ⟨tq, h', w, hr, ha, hlt, hd, -, hpass, -⟩ := gate_eq_accept E hg
    simp only [Reply.candidate.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨w, ha, hlt, hd, L, hpass.1, hpass.2.1, hP2 _ _ _ hpass⟩
  · rintro ⟨w, ha, hlt, hd, hex⟩
    obtain ⟨L, hg⟩ := gate_accepts_of E ha hlt hd (hSC s.q t h hex)
    exact ⟨L, _, hg⟩

theorem entityInterval {Fault : Type} (D : FaultDomain Q Key Fault) :
    EntityInterval E S D := by
  intro hId K a b c xs ys f hwf hab hbc hfa hfc
  obtain ⟨hwfb, -⟩ := trace_wf E S hab hwf
  obtain ⟨hwfc, -⟩ := trace_wf E S hbc hwfb
  have hka := (hId.2 _ _ hwf.1 f).1 hfa
  have hkc := (hId.2 _ _ hwfc.1 f).1 hfc
  exact (hId.2 _ _ hwfb.1 f).2 (t2 E S K a b c xs ys _ hwf hab hbc hka hkc)

end PostSQLFix.Proofs
