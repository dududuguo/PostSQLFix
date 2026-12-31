import PostSQLFix
import Binding
import Proofs.Gate
import Proofs.Run
import Proofs.Safety
import Extensions.Monitor
import Proofs.ReplayProof
import Proofs.K2aProof
import Proofs.Binding.Detect
import Proofs.Binding.Repair
import Proofs.Binding.Example
import Proofs.Binding.Acceptance
import Extensions.Binding
import Proofs.Ext.BindingA

/-! ConstructiveRepair, Solvability and ExactOutputs for the binding fragment. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Extensions.Binding.Proofs
open PostSQLFix PostSQLFix.Proofs PostSQLFix.Binding PostSQLFix.Binding.Proofs
  PostSQLFix.Extensions PostSQLFix.Extensions.Binding

/-! ### Small facts about references -/

theorem bound_qual_iff (r : Role) (col : String) : Bound ⟨some r, col⟩ ↔ Exposes r col := by
  constructor
  · rintro ⟨r', ⟨hq, he⟩, -⟩
    rcases hq with hq | hq
    · cases hq
    · simp only [Option.some.injEq] at hq
      subst hq
      exact he
  · intro h
    exact bound_target ⟨⟨none, col⟩, r⟩ h

theorem bound_exposes {x : Ref} (h : Bound x) : ∃ r, Exposes r x.column := by
  obtain ⟨r, hr, -⟩ := h
  exact ⟨r, hr.2⟩

theorem violations_eq_empty_iff (q : Query) : violations q = ∅ ↔ ∀ i, Bound (atSite q i) := by
  constructor
  · intro h i
    by_contra hb
    have hmem := (detection q (atSite q i)).2 ⟨⟨i, rfl⟩, hb⟩
    rw [h] at hmem
    simp at hmem
  · intro h
    ext k
    cases k with
    | unbound x =>
      simp only [Finset.notMem_empty, iff_false]
      intro hmem
      obtain ⟨⟨i, hi⟩, hb⟩ := (detection q x).1 hmem
      exact hb (hi ▸ h i)

theorem exists_unbound_of_ne {q : Query} (h : violations q ≠ ∅) : ∃ i, ¬ Bound (atSite q i) := by
  by_contra hc
  push Not at hc
  exact h ((violations_eq_empty_iff q).2 hc)

theorem run_eq (K : Nat) (q : Query) (P : Policy) :
    run environment K q P =
      some (drive environment K P (K * (violations q).card) (init q (violations q)) []) := rfl

/-! ### Executions -/

theorem exec_query_inv (R : Query → Prop)
    (hR : ∀ q e, R q → e ∈ choices q → R (applyEdit q e))
    {K : Nat} {c d : Cursor Query Key} {es : List (Event Query Key Edit Bool)}
    (hex : Execution environment K c es d) (h0 : R c.state.q) : R d.state.q := by
  induction hex with
  | nil c => exact h0
  | cons hen hadv rest ih =>
    rename_i c0 d0 f0 e0 es0
    have hd : d0 = recordedNext c0 ⟨e0.reply, gate environment c0.state e0.reply⟩ :=
      (Prod.mk.inj hadv).2.symm
    subst hd
    cases hg : gate environment c0.state e0.reply with
    | reject why =>
      simp only [recordedNext, hg] at ih
      exact ih h0
    | accept L t =>
      obtain ⟨ed, h, hed, -, -, rfl⟩ := accept_inv hg
      simp only [recordedNext, hg] at ih
      exact ih (hR _ _ h0 hed)

theorem exec_K0 {c d : Cursor Query Key} {es : List (Event Query Key Edit Bool)}
    (hex : Execution environment 0 c es d) : d = c := by
  cases hex with
  | nil => rfl
  | cons hen => exact absurd hen.2 (Nat.not_lt_zero _)

theorem exec_emptyV {K : Nat} {c d : Cursor Query Key} {es : List (Event Query Key Edit Bool)}
    (hV : c.state.V = ∅) (hex : Execution environment K c es d) : d = c := by
  cases hex with
  | nil => rfl
  | cons hen => exact absurd hV hen.1

/-! ### A policy that always proposes an applicable edit reaches `clean` -/

theorem drive_good (K : Nat) (hK : 0 < K) (P : Policy) (Inv : Query → Prop)
    (hstep : ∀ (c : Cursor Query Key) (es : List (Event Query Key Edit Bool)),
      Inv c.state.q → violations c.state.q ≠ ∅ →
      ∃ e, Applicable c.state.q e ∧ P c es = .candidate (applyEdit c.state.q e) false ∧
        Inv (applyEdit c.state.q e)) :
    ∀ (m n : Nat) (c : Cursor Query Key) (es : List (Event Query Key Edit Bool)),
      c.j = 0 → c.state.V = violations c.state.q → Disjoint c.state.V c.state.H →
      Inv c.state.q → c.state.V.card = m → m ≤ n →
      ∃ log, (drive environment K P n c es).tag = .clean ∧
        (drive environment K P n c es).log = es ++ log ∧
        log.length = m ∧ countAccept log = m ∧
        Inv (drive environment K P n c es).last.state.q ∧
        (drive environment K P n c es).last.state.V = violations
          (drive environment K P n c es).last.state.q ∧
        (drive environment K P n c es).last.state.V = ∅ := by
  intro m
  induction m with
  | zero =>
    intro n c es _ hV _ hInv hcard _
    have hE : c.state.V = ∅ := Finset.card_eq_zero.1 hcard
    have hvE : violations c.state.q = ∅ := hV ▸ hE
    refine ⟨[], ?_⟩
    cases n with
    | zero => simp [drive, countAccept, hInv, hV, hvE]
    | succ n => simp [drive, countAccept, hInv, hV, hvE]
  | succ m ih =>
    intro n c es hj hV hd hInv hcard hmn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hne : violations c.state.q ≠ ∅ := by
      intro h; rw [hV, h] at hcard; simp at hcard
    obtain ⟨e, happ, hP, hInv'⟩ := hstep c es hInv hne
    have hviol : violations (applyEdit c.state.q e) =
        (violations c.state.q).erase (Key.unbound e.source) := (r2 c.state.q e happ).2
    have hmem : Key.unbound e.source ∈ violations c.state.q :=
      (detection c.state.q e.source).2 ⟨happ.1, happ.2.1⟩
    have hd' : Disjoint (violations (applyEdit c.state.q e)) c.state.H := by
      rw [hviol]
      exact Disjoint.mono_left (Finset.erase_subset _ _) (hV ▸ hd)
    have hg := takes_of (s := c.state) hV happ hd'
    unfold takes at hg
    set s' : State Query Key := ⟨applyEdit c.state.q e, violations (applyEdit c.state.q e),
      c.state.H ∪ (c.state.V \ violations (applyEdit c.state.q e))⟩ with hs'
    have hc0 : c.state.V.card ≠ 0 := by omega
    have hjK : ¬ c.j ≥ K := by omega
    have hdrive : drive environment K P (n' + 1) c es =
        drive environment K P n' ⟨s', 0⟩
          (es ++ [⟨.candidate (applyEdit c.state.q e) false, .accept {e} s'⟩]) := by
      simp only [drive, hc0, hjK, if_false, advance, hP, hg, recordedNext]
    have hcard' : s'.V.card = m := by
      simp only [hs', hviol, Finset.card_erase_of_mem hmem]
      rw [← hV, hcard]; rfl
    have hdisj' : Disjoint s'.V s'.H := by
      simp only [hs']
      rw [Finset.disjoint_union_right]
      exact ⟨hd', Finset.disjoint_sdiff⟩
    obtain ⟨log, htag, hlog, hlen, hcnt, hInvF, hVF, hEF⟩ :=
      ih n' ⟨s', 0⟩ _ rfl rfl hdisj' hInv' hcard' (by omega)
    rw [hdrive]
    refine ⟨⟨.candidate (applyEdit c.state.q e) false, .accept {e} s'⟩ :: log, htag, ?_, ?_, ?_,
      hInvF, hVF, hEF⟩
    · simp [hlog]
    · simp [hlen]
    · rw [countAccept_cons]; simp [hcnt]

/-! ### ConstructiveRepair -/

theorem supported_applyEdit {q : Query} (e : Edit) (h : Supported q) :
    Supported (applyEdit q e) := by
  intro i
  obtain ⟨r, hr⟩ := h i
  refine ⟨r, ?_⟩
  rw [atSite_applyEdit, rebind]
  split_ifs with hs
  · simp only [target, ← hs]; exact hr
  · exact hr

theorem constructiveRepair : ConstructiveRepair := by
  intro K q hK hsup
  have hstep : ∀ (c : Cursor Query Key) (es : List (Event Query Key Edit Bool)),
      Supported c.state.q → violations c.state.q ≠ ∅ →
      ∃ e, Applicable c.state.q e ∧ firstChoice c es = .candidate (applyEdit c.state.q e) false ∧
        Supported (applyEdit c.state.q e) := by
    intro c es hs hne
    obtain ⟨i, hub⟩ := exists_unbound_of_ne hne
    obtain ⟨r, hr⟩ := hs i
    have he0 : (⟨atSite c.state.q i, r⟩ : Edit) ∈ choices c.state.q :=
      (candidates _ _).2 ⟨⟨i, rfl⟩, hub, hr⟩
    cases hc : choices c.state.q with
    | nil => rw [hc] at he0; simp at he0
    | cons e rest =>
      have he : e ∈ choices c.state.q := by rw [hc]; exact List.mem_cons_self
      refine ⟨e, (candidates _ _).1 he, ?_, supported_applyEdit e hs⟩
      simp [firstChoice, hc]
  have hm : (violations q).card ≤ K * (violations q).card := by
    have := Nat.mul_le_mul_right (violations q).card (Nat.succ_le_of_lt hK)
    simpa using this
  obtain ⟨log, htag, hlog, hlen, hcnt, -, -, -⟩ :=
    drive_good K hK firstChoice Supported hstep (violations q).card _
      (init q (violations q)) [] rfl rfl (by simp [init]) hsup rfl hm
  refine ⟨_, run_eq K q firstChoice, htag, ?_, ?_⟩
  · rw [hlog, List.nil_append, hlen]
  · rw [hlog, List.nil_append, hlen, hcnt]

/-! ### Solvability -/

theorem solvability : Solvability := by
  intro K q
  constructor
  · rintro ⟨P, z, hz, htag⟩
    obtain ⟨z', hz', hex, -, hterm⟩ := run_spec environment K q (violations q) P rfl
    rw [hz] at hz'
    obtain rfl := Option.some.inj hz'
    have hVlast : z.last.state.V = ∅ := by
      rcases hterm with ⟨-, hV⟩ | ⟨ht, -⟩
      · exact hV
      · rw [htag] at ht; cases ht
    by_cases hall : ∀ i, Bound (atSite q i)
    · exact Or.inl hall
    right
    have hKpos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h0 | h
      · subst h0
        have hlast := exec_K0 hex
        rw [hlast] at hVlast
        exact absurd ((violations_eq_empty_iff q).1 (by simpa [init] using hVlast)) hall
      · exact h
    refine ⟨hKpos, fun i => ?_⟩
    have hb := cleanBindings K q P z hz htag i
    obtain ⟨-, hcol, -, -⟩ := stableSites K q z.log z.last hex
    obtain ⟨r, hr⟩ := bound_exposes hb
    exact ⟨r, hcol i ▸ hr⟩
  · rintro (hall | ⟨hK, hsup⟩)
    · let P : Policy := fun _ _ => .invalid
      obtain ⟨z, hz, hex, -, hterm⟩ := run_spec environment K q (violations q) P rfl
      refine ⟨P, z, hz, ?_⟩
      have hV : violations q = ∅ := (violations_eq_empty_iff q).2 hall
      have hlast := exec_emptyV (by simpa [init] using hV) hex
      rcases hterm with ⟨ht, -⟩ | ⟨-, hne, -⟩
      · exact ht
      · exact absurd (by rw [hlast]; simpa [init] using hV) hne
    · obtain ⟨z, hz, htag, -⟩ := constructiveRepair K q hK hsup
      exact ⟨firstChoice, z, hz, htag⟩

/-! ### ExactOutputs -/

/-- Candidate edits towards a fixed target `t`: for every currently unbound site,
    requalify it with the owner that `t` uses at the same site. -/
def pickEdits (t cur : Query) : List Edit :=
  ([Site.first, Site.second, Site.filterCol].filter
      fun i => (owners (atSite cur i)).length != 1).map
    fun i => ⟨atSite cur i, ((atSite t i).qualifier).getD .floor⟩

def towards (t : Query) : Policy :=
  fun c _ => match (pickEdits t c.state.q).head? with
    | some e => .candidate (applyEdit c.state.q e) false
    | none => .invalid

theorem mem_pickEdits {t cur : Query} {e : Edit} (h : e ∈ pickEdits t cur) :
    ∃ i, ¬ Bound (atSite cur i) ∧ e = ⟨atSite cur i, ((atSite t i).qualifier).getD .floor⟩ := by
  simp only [pickEdits, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at h
  obtain ⟨i, ⟨-, hlen⟩, rfl⟩ := h
  exact ⟨i, fun hb => hlen ((r1 _).2 hb), rfl⟩

theorem pickEdits_ne_nil {t cur : Query} {i : Site} (h : ¬ Bound (atSite cur i)) :
    pickEdits t cur ≠ [] := by
  have hlen : (owners (atSite cur i)).length ≠ 1 := fun hl => h ((r1 _).1 hl)
  intro hnil
  have hmem : (⟨atSite cur i, ((atSite t i).qualifier).getD .floor⟩ : Edit) ∈ pickEdits t cur := by
    simp only [pickEdits, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
    exact ⟨i, ⟨by cases i <;> simp, hlen⟩, rfl⟩
  rw [hnil] at hmem
  simp at hmem

/-- Invariant towards `t`: every site holds its original value or its final value. -/
def Towards (q t cur : Query) : Prop :=
  cur.threshold = q.threshold ∧ ∀ i, atSite cur i = atSite q i ∨ atSite cur i = atSite t i

theorem towards_step {q t : Query} (hvc : ValidCompletion q t) (c : Cursor Query Key)
    (es : List (Event Query Key Edit Bool)) (hinv : Towards q t c.state.q)
    (hne : violations c.state.q ≠ ∅) :
    ∃ e, Applicable c.state.q e ∧ towards t c es = .candidate (applyEdit c.state.q e) false ∧
      Towards q t (applyEdit c.state.q e) := by
  obtain ⟨hthr, hsites⟩ := hinv
  obtain ⟨-, hvalid, hcons⟩ := hvc
  obtain ⟨i0, hub0⟩ := exists_unbound_of_ne hne
  cases hl : pickEdits t c.state.q with
  | nil => exact absurd hl (pickEdits_ne_nil hub0)
  | cons e rest =>
    have hemem : e ∈ pickEdits t c.state.q := by rw [hl]; exact List.mem_cons_self
    obtain ⟨i, hub, rfl⟩ := mem_pickEdits hemem
    obtain ⟨hbt, hcolt, -, hqualt⟩ := hvalid i
    -- the current value at `i` is the original one, which is unbound
    have hcq : atSite c.state.q i = atSite q i := by
      rcases hsites i with h | h
      · exact h
      · exact absurd (h ▸ hbt) hub
    have hubq : ¬ Bound (atSite q i) := hcq ▸ hub
    obtain ⟨r, hr⟩ : ∃ r, (atSite t i).qualifier = some r :=
      Option.ne_none_iff_exists'.1 (hqualt hubq)
    have hti : atSite t i = ⟨some r, (atSite q i).column⟩ := by
      rcases ht : atSite t i with ⟨qual, col⟩
      rw [ht] at hr hcolt
      simp only at hr hcolt
      rw [hr, hcolt]
    have hexp : Exposes r (atSite q i).column := by
      rw [hti] at hbt
      exact (bound_qual_iff _ _).1 hbt
    have htarget : target ⟨atSite c.state.q i, r⟩ = atSite t i := by
      simp only [target, hcq, hti]
    refine ⟨⟨atSite c.state.q i, r⟩, ⟨⟨i, rfl⟩, hub, hcq ▸ hexp⟩, ?_, ?_⟩
    · simp only [towards, hl, List.head?_cons, hr, Option.getD_some]
    · refine ⟨hthr, fun j => ?_⟩
      rw [atSite_applyEdit, rebind]
      split_ifs with hs
      · right
        simp only at hs
        rw [htarget]
        -- site j holds the same original unbound value as site i
        have hjq : atSite c.state.q j = atSite q j := by
          rcases hsites j with h | h
          · exact h
          · exfalso
            have hb := (hvalid j).1
            rw [← h, hs, hcq] at hb
            exact hubq hb
        exact hcons i j (by rw [← hcq, ← hs, hjq])
      · exact hsites j

theorem exactOutputs : ExactOutputs := by
  intro K q t hK
  constructor
  · rintro ⟨P, z, hz, htag, hq⟩
    obtain ⟨z', hz', hex, -, -⟩ := run_spec environment K q (violations q) P rfl
    rw [hz] at hz'
    obtain rfl := Option.some.inj hz'
    obtain ⟨hthr, hcol, hbnd, heq⟩ := stableSites K q z.log z.last hex
    have hqual := exec_query_inv
      (fun q' => ∀ i, atSite q' i = atSite q i ∨ (atSite q' i).qualifier ≠ none)
      (by
        intro q' e hR _ i
        rw [atSite_applyEdit, rebind]
        split_ifs
        · right; simp [target]
        · exact hR i)
      hex (fun i => Or.inl rfl)
    have hb := cleanBindings K q P z hz htag
    subst hq
    refine ⟨hthr, fun i => ⟨hb i, hcol i, hbnd i, fun hnb => ?_⟩, heq⟩
    rcases hqual i with h | h
    · exact absurd (h ▸ hb i) hnb
    · exact h
  · intro hvc
    have hm : (violations q).card ≤ K * (violations q).card := by
      have := Nat.mul_le_mul_right (violations q).card (Nat.succ_le_of_lt hK)
      simpa using this
    obtain ⟨log, htag, -, -, -, hInv, hVF, hEF⟩ :=
      drive_good K hK (towards t) (Towards q t) (towards_step hvc) (violations q).card _
        (init q (violations q)) [] rfl rfl (by simp [init])
        ⟨rfl, fun _ => Or.inl rfl⟩ rfl hm
    refine ⟨towards t, _, run_eq K q (towards t), htag, ?_⟩
    set u := (drive environment K (towards t) (K * (violations q).card)
      (init q (violations q)) []).last.state.q
    have hall : ∀ i, Bound (atSite u i) :=
      (violations_eq_empty_iff u).1 (hVF ▸ hEF)
    obtain ⟨hthr, hsites⟩ := hInv
    obtain ⟨hthrt, hvalid, -⟩ := hvc
    apply readExt
    intro p
    cases p with
    | ref i =>
      simp only [PostSQLFix.Binding.read, Value.ref.injEq]
      rcases hsites i with h | h
      · rw [h]
        exact ((hvalid i).2.2.1 (h ▸ hall i)).symm
      · exact h
    | threshold =>
      simp only [PostSQLFix.Binding.read, Value.literal.injEq]
      rw [hthr, hthrt]

end PostSQLFix.Extensions.Binding.Proofs
