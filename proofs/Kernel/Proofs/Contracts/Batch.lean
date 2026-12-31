import Contracts
import Proofs.Gate
import Proofs.Run
import Proofs.Binding.Detect
import Proofs.Binding.Repair
import Proofs.Ext.BindingA

/-! Proofs of `PostSQLFix.Contracts.Batch.Targets`: atomic qualifier plans. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Contracts.Batch.Proofs
open PostSQLFix PostSQLFix.Proofs PostSQLFix.Binding PostSQLFix.Binding.Proofs
  PostSQLFix.Contracts.Batch PostSQLFix.Extensions.Binding.Proofs

/-! ### Recognition -/

theorem recognizes : Recognizes := by
  intro q es
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.contains_iff_mem, compatible, decide_eq_true_eq, Legal]
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨hne, fun e he => (candidates q e).1 (hall e he).1, ?_⟩
    intro e he f hf hs
    rcases (hall e he).2 f hf with h | h
    · exact absurd hs h
    · exact h
  · rintro ⟨hne, happ, hcons⟩
    refine ⟨hne, fun e he => ⟨(candidates q e).2 (happ e he), fun f hf => ?_⟩⟩
    by_cases hs : e.source = f.source
    · exact Or.inr (hcons e he f hf hs)
    · exact Or.inl hs

/-! ### Pointwise description of `applyAll` -/

theorem atSite_applyAll (q : Query) (es : List Edit) (i : Site) :
    atSite (applyAll q es) i = es.foldl (fun x e => rebind e x) (atSite q i) := by
  induction es generalizing q with
  | nil => rfl
  | cons e es ih =>
    simp only [applyAll, List.foldl_cons] at ih ⊢
    rw [ih, atSite_applyEdit]

theorem threshold_applyAll (q : Query) (es : List Edit) :
    (applyAll q es).threshold = q.threshold := by
  induction es generalizing q with
  | nil => rfl
  | cons e es ih =>
    simp only [applyAll, List.foldl_cons] at ih ⊢
    rw [ih]; rfl

/-- Unbound sources, bound targets and a consistent owner per source. -/
def Good (es : List Edit) : Prop :=
  (∀ e ∈ es, ¬ Bound e.source ∧ Exposes e.owner e.source.column) ∧
  ∀ e ∈ es, ∀ f ∈ es, e.source = f.source → e.owner = f.owner

theorem good_of_legal {q : Query} {es : List Edit} (h : Legal q es) : Good es :=
  ⟨fun e he => ⟨(h.2.1 e he).2.1, (h.2.1 e he).2.2⟩, h.2.2⟩

theorem good_of_check {q : Query} {es : List Edit} (h : check q es = true) : Good es :=
  good_of_legal ((recognizes q es).1 h)

theorem target_ne_source {e f : Edit} (he : Exposes e.owner e.source.column)
    (hf : ¬ Bound f.source) : target e ≠ f.source := by
  intro h
  exact hf (h ▸ bound_target e he)

theorem fold_rebind_not (es : List Edit) (x : Ref) (h : ∀ e ∈ es, e.source ≠ x) :
    es.foldl (fun x e => rebind e x) x = x := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    have hx : rebind e x = x := by
      simp only [rebind]
      rw [if_neg (fun h' => h e List.mem_cons_self h'.symm)]
    rw [hx]
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf))

theorem fold_rebind_mem (es : List Edit) (hg : Good es) (e : Edit) (he : e ∈ es) (x : Ref)
    (hx : e.source = x) : es.foldl (fun x e => rebind e x) x = target e := by
  induction es generalizing x with
  | nil => simp at he
  | cons e0 rest ih =>
    simp only [List.foldl_cons]
    have hg' : Good rest :=
      ⟨fun f hf => hg.1 f (List.mem_cons_of_mem _ hf),
        fun f hf g hg2 => hg.2 f (List.mem_cons_of_mem _ hf) g (List.mem_cons_of_mem _ hg2)⟩
    by_cases h0 : x = e0.source
    · have hr : rebind e0 x = target e0 := by simp only [rebind]; rw [if_pos h0]
      rw [hr]
      have hexp0 := (hg.1 e0 List.mem_cons_self).2
      rw [fold_rebind_not rest (target e0)
        (fun f hf => (target_ne_source hexp0 (hg.1 f (List.mem_cons_of_mem _ hf)).1).symm)]
      have hsrc : e.source = e0.source := hx.trans h0
      have hown : e.owner = e0.owner := hg.2 e he e0 List.mem_cons_self hsrc
      simp only [target, hsrc, hown]
    · have hr : rebind e0 x = x := by simp only [rebind]; rw [if_neg h0]
      rw [hr]
      have hmem : e ∈ rest := by
        rcases List.mem_cons.1 he with h | h
        · subst h; exact absurd hx.symm h0
        · exact h
      exact ih hg' hmem x hx

theorem site_applyAll_mem {q : Query} {es : List Edit} (hg : Good es) {e : Edit} (he : e ∈ es)
    {i : Site} (hi : atSite q i = e.source) : atSite (applyAll q es) i = target e := by
  rw [atSite_applyAll]
  exact fold_rebind_mem es hg e he _ hi.symm

theorem site_applyAll_not {q : Query} {es : List Edit} {i : Site}
    (hi : ∀ e ∈ es, e.source ≠ atSite q i) : atSite (applyAll q es) i = atSite q i := by
  rw [atSite_applyAll]
  exact fold_rebind_not es _ hi

theorem query_ext {q t : Query} (hs : ∀ i, atSite q i = atSite t i)
    (ht : q.threshold = t.threshold) : q = t := by
  apply readExt
  intro p
  cases p with
  | ref i => simp only [PostSQLFix.Binding.read, hs i]
  | threshold => simp only [PostSQLFix.Binding.read, ht]

theorem applyAll_congr {q : Query} {es fs : List Edit} (hg : Good es) (hf : Good fs)
    (hmem : ∀ e, e ∈ es ↔ e ∈ fs) : applyAll q es = applyAll q fs := by
  apply query_ext _ (by rw [threshold_applyAll, threshold_applyAll])
  intro i
  by_cases h : ∃ e ∈ es, e.source = atSite q i
  · obtain ⟨e, he, hs⟩ := h
    rw [site_applyAll_mem hg he hs.symm, site_applyAll_mem hf ((hmem e).1 he) hs.symm]
  · push Not at h
    rw [site_applyAll_not h, site_applyAll_not (fun e he => h e ((hmem e).2 he))]

/-! ### OrderIndependent -/

theorem orderIndependent : OrderIndependent := by
  intro q es fs hc hset
  have hmem : ∀ e, e ∈ es ↔ e ∈ fs := by
    intro e
    rw [← List.mem_toFinset, hset, List.mem_toFinset]
  obtain ⟨hne, happ, hcons⟩ := (recognizes q es).1 hc
  have hl : Legal q fs := by
    refine ⟨?_, fun e he => happ e ((hmem e).2 he),
      fun e he f hf => hcons e ((hmem e).2 he) f ((hmem f).2 hf)⟩
    intro hnil
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil es hne
    have := (hmem e).1 he
    rw [hnil] at this
    simp at this
  exact ⟨(recognizes q fs).2 hl,
    applyAll_congr (good_of_legal ⟨hne, happ, hcons⟩) (good_of_legal hl) hmem⟩

/-! ### NetEffect -/

theorem mem_keys (es : List Edit) (x : Ref) :
    Key.unbound x ∈ keys es ↔ ∃ e ∈ es, e.source = x := by
  simp [keys]

theorem keys_subset {q : Query} {es : List Edit} (hl : Legal q es) : keys es ⊆ violations q := by
  intro k hk
  cases k with
  | unbound x =>
    obtain ⟨e, he, rfl⟩ := (mem_keys es x).1 hk
    exact (detection q e.source).2 ⟨(hl.2.1 e he).1, (hl.2.1 e he).2.1⟩

theorem violations_applyAll {q : Query} {es : List Edit} (hl : Legal q es) :
    violations (applyAll q es) = violations q \ keys es := by
  have hg := good_of_legal hl
  ext k
  cases k with
  | unbound x =>
    rw [Finset.mem_sdiff, detection, detection, mem_keys]
    constructor
    · rintro ⟨⟨i, hi⟩, hb⟩
      by_cases h : ∃ e ∈ es, e.source = atSite q i
      · exfalso
        obtain ⟨e, he, hs⟩ := h
        rw [site_applyAll_mem hg he hs.symm] at hi
        exact hb (hi ▸ bound_target e (hg.1 e he).2)
      · push Not at h
        rw [site_applyAll_not h] at hi
        refine ⟨⟨⟨i, hi⟩, hb⟩, ?_⟩
        rintro ⟨e, he, hs⟩
        exact h e he (hs.trans hi.symm)
    · rintro ⟨⟨⟨i, hi⟩, hb⟩, hnk⟩
      have hnot : ∀ e ∈ es, e.source ≠ atSite q i := by
        intro e he hs
        exact hnk ⟨e, he, hs.trans hi⟩
      exact ⟨⟨i, (site_applyAll_not hnot).trans hi⟩, hb⟩

theorem slotPlan_applyAll {q : Query} {es : List Edit} (hl : Legal q es) :
    SlotPlan slots q (applyAll q es) es.toFinset := by
  have hg := good_of_legal hl
  refine ⟨?_, ?_⟩
  · intro e he
    rw [List.mem_toFinset] at he
    have happ := hl.2.1 e he
    refine ⟨happ, ?_, ?_⟩
    · intro i hi
      rw [site_applyAll_mem hg he hi]
      exact ⟨rfl, bound_target e happ.2.2⟩
    · rintro p v ⟨i, rfl, hi, rfl⟩
      refine ⟨⟨i, rfl, hi, hi ▸ happ.2.1⟩, ?_⟩
      show Value.ref (atSite (applyAll q es) i) = Value.ref (target e)
      rw [site_applyAll_mem hg he hi]
  · intro p hp
    cases p with
    | threshold =>
      show Value.literal (applyAll q es).threshold = Value.literal q.threshold
      rw [threshold_applyAll]
    | ref i =>
      show Value.ref (atSite (applyAll q es) i) = Value.ref (atSite q i)
      have hnot : ∀ e ∈ es, e.source ≠ atSite q i := by
        intro e he hs
        exact hp ⟨e, List.mem_toFinset.2 he, .ref (target e), i, rfl, hs.symm, rfl⟩
      rw [site_applyAll_not hnot]

theorem netEffect : NetEffect := by
  intro q es hc
  have hl := (recognizes q es).1 hc
  have hviol := violations_applyAll hl
  have hsub := keys_subset hl
  have hcard : (violations (applyAll q es)).card + (keys es).card = (violations q).card := by
    rw [hviol]; exact Finset.card_sdiff_add_card_eq_card hsub
  have hpos : 0 < (keys es).card := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil es hl.1
    exact Finset.card_pos.2 ⟨_, (mem_keys es e.source).2 ⟨e, he, rfl⟩⟩
  exact ⟨slotPlan_applyAll hl, hviol, hcard, by omega⟩

/-! ### ExactChecker -/

theorem exactChecker : ExactChecker := by
  intro q t es
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, rfl⟩
    have hl := (recognizes q es).1 hc
    exact ⟨hl, slotPlan_applyAll hl⟩
  · rintro ⟨hl, hplan⟩
    refine ⟨(recognizes q es).2 hl, ?_⟩
    have hg := good_of_legal hl
    obtain ⟨hops, hframe⟩ := hplan
    apply query_ext
    · intro i
      by_cases h : ∃ e ∈ es, e.source = atSite q i
      · obtain ⟨e, he, hs⟩ := h
        rw [site_applyAll_mem hg he hs.symm]
        have hw := (hops e (List.mem_toFinset.2 he)).2.2 (.ref i) (.ref (target e))
          ⟨i, rfl, hs.symm, rfl⟩
        have hr : Value.ref (atSite t i) = Value.ref (target e) := hw.2
        simp only [Value.ref.injEq] at hr
        exact hr.symm
      · push Not at h
        rw [site_applyAll_not h]
        have hr : Value.ref (atSite t i) = Value.ref (atSite q i) := by
          apply hframe (.ref i)
          rintro ⟨e, he, v, j, hj, hs, -⟩
          simp only [Pos.ref.injEq] at hj
          subst hj
          exact h e (List.mem_toFinset.1 he) hs.symm
        simp only [Value.ref.injEq] at hr
        exact hr.symm
    · have hr : Value.literal t.threshold = Value.literal q.threshold := by
        apply hframe .threshold
        rintro ⟨e, -, v, j, hj, -⟩
        cases hj
      simp only [Value.literal.injEq] at hr
      rw [threshold_applyAll, hr]

/-! ### Serializable -/

theorem nodup_eraseDups : ∀ (l : List Edit), l.eraseDups.Nodup
  | [] => by simp
  | e :: rest => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups]
    simp
  termination_by l => l.length
  decreasing_by
    simp only [List.length_cons]
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem applicable_applyEdit_of_ne {q : Query} {e f : Edit} (hf : Applicable q f)
    (hne : e.source ≠ f.source) : Applicable (applyEdit q e) f := by
  obtain ⟨⟨i, hi⟩, hnb, hexp⟩ := hf
  refine ⟨⟨i, ?_⟩, hnb, hexp⟩
  rw [atSite_applyEdit, rebind, if_neg (by rw [hi]; exact fun h => hne h.symm), hi]

theorem sdiff_erase_self {s : Finset Key} {x : Key} (hx : x ∈ s) : s \ s.erase x = {x} := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hn⟩
    by_contra hne
    exact hn ⟨hne, hy⟩
  · rintro rfl
    exact ⟨hx, fun h => h.1 rfl⟩

/-- The accumulator step used by `serial`. -/
def serialStep (acc : Cursor Query Key × List (Event Query Key Edit Bool)) (e : Edit) :
    Cursor Query Key × List (Event Query Key Edit Bool) :=
  let (ev, d) := advance environment acc.1 (.candidate (applyEdit acc.1.state.q e) false)
  (d, acc.2 ++ [ev])

theorem serial_eq (q : Query) (es : List Edit) :
    serial q es = (es.foldl serialStep (init q (violations q), [])).2 := rfl

theorem keys_cons (e : Edit) (es : List Edit) :
    keys (e :: es) = insert (Key.unbound e.source) (keys es) := by
  simp [keys]

theorem serial_fold : ∀ (es : List Edit) (c : Cursor Query Key)
    (acc : List (Event Query Key Edit Bool)),
    c.j = 0 → c.state.V = violations c.state.q → Disjoint c.state.V c.state.H →
    (∀ e ∈ es, Applicable c.state.q e) → es.Pairwise (fun e f => e.source ≠ f.source) →
    ∃ log, (es.foldl serialStep (c, acc)).2 = acc ++ log ∧
      Execution environment 1 c log (es.foldl serialStep (c, acc)).1 ∧
      (es.foldl serialStep (c, acc)).1 =
        ⟨⟨applyAll c.state.q es, violations (applyAll c.state.q es), c.state.H ∪ keys es⟩, 0⟩ ∧
      countAccept log = es.length
  | [], c, acc, hj, hV, _, _, _ => by
    refine ⟨[], by simp, Execution.nil c, ?_, by simp [countAccept]⟩
    rcases c with ⟨⟨q, V, H⟩, j⟩
    simp only at hj hV
    subst hj hV
    simp [applyAll, keys]
  | e :: rest, c, acc, hj, hV, hd, happ, hpw => by
    have he := happ e List.mem_cons_self
    have hviol : violations (applyEdit c.state.q e) =
        (violations c.state.q).erase (Key.unbound e.source) := (r2 c.state.q e he).2
    have hmem : Key.unbound e.source ∈ violations c.state.q :=
      (detection c.state.q e.source).2 ⟨he.1, he.2.1⟩
    have hd' : Disjoint (violations (applyEdit c.state.q e)) c.state.H := by
      rw [hviol]; exact Disjoint.mono_left (Finset.erase_subset _ _) (hV ▸ hd)
    have hg := takes_of (s := c.state) hV he hd'
    unfold PostSQLFix.Extensions.Binding.takes at hg
    set s' : State Query Key := ⟨applyEdit c.state.q e, violations (applyEdit c.state.q e),
      c.state.H ∪ (c.state.V \ violations (applyEdit c.state.q e))⟩ with hs'
    have hadv : advance environment c (.candidate (applyEdit c.state.q e) false) =
        (⟨.candidate (applyEdit c.state.q e) false, .accept {e} s'⟩, ⟨s', 0⟩) := by
      simp only [advance, hg, recordedNext]
    have hstep : serialStep (c, acc) e =
        (⟨s', 0⟩, acc ++ [⟨.candidate (applyEdit c.state.q e) false, .accept {e} s'⟩]) := by
      simp only [serialStep, hadv]
    have hen : Enabled 1 c := ⟨fun h => by rw [← hV, h] at hmem; simp at hmem, by omega⟩
    obtain ⟨hpw1, hpw2⟩ := List.pairwise_cons.1 hpw
    have happ' : ∀ f ∈ rest, Applicable s'.q f := fun f hf =>
      applicable_applyEdit_of_ne (happ f (List.mem_cons_of_mem _ hf)) (hpw1 f hf)
    have hdisj' : Disjoint s'.V s'.H := by
      simp only [hs']
      rw [Finset.disjoint_union_right]
      exact ⟨hd', Finset.disjoint_sdiff⟩
    obtain ⟨log, hlog, hex, hlast, hcnt⟩ :=
      serial_fold rest ⟨s', 0⟩ _ rfl rfl hdisj' happ' hpw2
    simp only [List.foldl_cons, hstep]
    refine ⟨⟨.candidate (applyEdit c.state.q e) false, .accept {e} s'⟩ :: log, ?_,
      Execution.cons hen hadv hex, ?_, ?_⟩
    · rw [hlog]; simp
    · rw [hlast]
      have hH : s'.H ∪ keys rest = c.state.H ∪ keys (e :: rest) := by
        simp only [hs', hviol, ← hV, sdiff_erase_self (hV ▸ hmem), keys_cons]
        ext k
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        tauto
      simp only [hH]
      rfl
    · rw [countAccept_cons]; simp [hcnt]

theorem pairwise_source_of_nodup {es : List Edit} (hnd : es.Nodup)
    (hcons : ∀ e ∈ es, ∀ f ∈ es, e.source = f.source → e.owner = f.owner) :
    es.Pairwise (fun e f => e.source ≠ f.source) := by
  refine List.Pairwise.imp_of_mem ?_ hnd
  intro e f he hf hne hs
  apply hne
  have ho := hcons e he f hf hs
  cases e; cases f
  simp_all

theorem serializable : Serializable := by
  intro q es hc
  have hl := (recognizes q es).1 hc
  have hg := good_of_legal hl
  set ds := es.eraseDups with hds
  have hmem : ∀ e, e ∈ ds ↔ e ∈ es := fun e => List.mem_eraseDups
  have hnd : ds.Nodup := nodup_eraseDups es
  have hcons : ∀ e ∈ ds, ∀ f ∈ ds, e.source = f.source → e.owner = f.owner :=
    fun e he f hf => hl.2.2 e ((hmem e).1 he) f ((hmem f).1 hf)
  have hpw := pairwise_source_of_nodup hnd hcons
  have hgd : Good ds :=
    ⟨fun e he => hg.1 e ((hmem e).1 he), hcons⟩
  obtain ⟨log, hlog, hex, hlast, hcnt⟩ :=
    serial_fold ds (init q (violations q)) [] rfl rfl (by simp [init])
      (fun e he => hl.2.1 e ((hmem e).1 he)) hpw
  have hkeys : keys ds = keys es := by
    ext k
    cases k with
    | unbound x => simp only [mem_keys, hmem]
  have happly : applyAll q ds = applyAll q es := applyAll_congr hgd hg hmem
  have hcard : (keys es).card = ds.length := by
    rw [← hkeys, keys, List.toFinset_card_of_nodup, List.length_map]
    rw [List.Nodup, List.pairwise_map]
    exact hpw.imp (fun h1 h2 => h1 (Key.unbound.inj h2))
  have hlog' : serial q ds = log := by rw [serial_eq, hlog, List.nil_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlog']
    have := hex
    rw [hlast] at this
    simpa [init, happly, hkeys] using this
  · rw [hlog', hcnt]
  · rw [hlog', hcnt, hcard]

/-! ### Factorization -/

/-- Invariant along an execution, relative to the original query `q`. -/
def FInv (q : Query) (es : List Edit) (s : State Query Key) : Prop :=
  s.q = applyAll q es ∧ s.V = violations s.q ∧ s.H = keys es ∧
  (∀ e ∈ es, Applicable q e) ∧ es.Pairwise (fun e f => e.source ≠ f.source) ∧
  (∀ e ∈ es, ∀ i, atSite s.q i ≠ e.source) ∧
  (∀ i, atSite s.q i = atSite q i ∨ Bound (atSite s.q i))

theorem fInv_step {q : Query} {es : List Edit} {s : State Query Key} {e : Edit}
    (hinv : FInv q es s) (he : e ∈ choices s.q) :
    FInv q (es ++ [e]) ⟨applyEdit s.q e, violations (applyEdit s.q e),
      s.H ∪ (s.V \ violations (applyEdit s.q e))⟩ := by
  obtain ⟨hq, hV, hH, happ, hpw, hgone, horig⟩ := hinv
  have happe : Applicable s.q e := (candidates s.q e).1 he
  obtain ⟨⟨i0, hi0⟩, hnb, hexp⟩ := happe
  have hviol : violations (applyEdit s.q e) =
      (violations s.q).erase (Key.unbound e.source) := (r2 s.q e ⟨⟨i0, hi0⟩, hnb, hexp⟩).2
  have hmem : Key.unbound e.source ∈ violations s.q :=
    (detection s.q e.source).2 ⟨⟨i0, hi0⟩, hnb⟩
  have hqi0 : atSite s.q i0 = atSite q i0 := by
    rcases horig i0 with h | h
    · exact h
    · exact absurd (hi0 ▸ h) hnb
  have happq : Applicable q e := ⟨⟨i0, hqi0 ▸ hi0⟩, hnb, hexp⟩
  have htne : ∀ f : Edit, ¬ Bound f.source → target e ≠ f.source :=
    fun f hf => target_ne_source hexp hf
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hq, applyAll, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · simp only [hviol, ← hV, sdiff_erase_self (hV ▸ hmem), hH]
    ext k
    simp only [keys, List.map_append, List.toFinset_append, Finset.mem_union,
      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, Finset.mem_singleton]
    tauto
  · intro f hf
    rcases List.mem_append.1 hf with h | h
    · exact happ f h
    · rw [List.mem_singleton.1 h]; exact happq
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro f hf g hg
    rw [List.mem_singleton.1 hg]
    intro hs
    exact hgone f hf i0 (hi0.trans hs.symm)
  · intro f hf i
    rw [atSite_applyEdit, rebind]
    have hfnb : ¬ Bound f.source := by
      rcases List.mem_append.1 hf with h | h
      · exact (happ f h).2.1
      · rw [List.mem_singleton.1 h]; exact hnb
    split_ifs with hs
    · exact htne f hfnb
    · rcases List.mem_append.1 hf with h | h
      · exact hgone f h i
      · rw [List.mem_singleton.1 h]; exact hs
  · intro i
    rw [atSite_applyEdit, rebind]
    split_ifs with hs
    · exact Or.inr (bound_target e hexp)
    · exact horig i

theorem fInv_exec {K : Nat} {q : Query} {c d : Cursor Query Key}
    {log : List (Event Query Key Edit Bool)} (hex : Execution environment K c log d) :
    ∀ es, FInv q es c.state → ∃ es', FInv q (es ++ es') d.state ∧ es'.length = countAccept log := by
  induction hex with
  | nil c =>
    intro es h
    exact ⟨[], by simpa using h, by simp [countAccept]⟩
  | cons hen hadv rest ih =>
    rename_i c0 d0 f0 e0 es0
    intro es h
    have hd : d0 = recordedNext c0 ⟨e0.reply, gate environment c0.state e0.reply⟩ :=
      (Prod.mk.inj hadv).2.symm
    have he0 : e0 = ⟨e0.reply, gate environment c0.state e0.reply⟩ := (Prod.mk.inj hadv).1.symm
    subst hd
    cases hg : gate environment c0.state e0.reply with
    | reject why =>
      simp only [recordedNext, hg] at ih
      obtain ⟨es', h', hlen⟩ := ih es h
      refine ⟨es', h', ?_⟩
      rw [countAccept_cons, hlen, he0, hg]
      simp
    | accept L t =>
      obtain ⟨ed, hh, hed, -, -, rfl⟩ := accept_inv hg
      simp only [recordedNext, hg] at ih
      obtain ⟨es', h', hlen⟩ := ih (es ++ [ed]) (fInv_step h hed)
      refine ⟨ed :: es', by simpa using h', ?_⟩
      rw [countAccept_cons, ← hlen, he0, hg]
      simp

theorem pairwise_source_eq : ∀ {es : List Edit},
    es.Pairwise (fun e f => e.source ≠ f.source) →
    ∀ {e f : Edit}, e ∈ es → f ∈ es → e.source = f.source → e = f
  | [], _, _, _, he, _, _ => by simp at he
  | x :: xs, hpw, e, f, he, hf, hs => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 hpw
    rcases List.mem_cons.1 he with rfl | he'
    · rcases List.mem_cons.1 hf with rfl | hf'
      · rfl
      · exact absurd hs (hx f hf')
    · rcases List.mem_cons.1 hf with rfl | hf'
      · exact absurd hs.symm (hx e he')
      · exact pairwise_source_eq hxs he' hf' hs

theorem factorization : Factorization := by
  intro k q log c hex hpos
  have h0 : FInv q [] (init q (violations q)).state :=
    ⟨rfl, rfl, rfl, by simp, List.Pairwise.nil, by simp, fun _ => Or.inl rfl⟩
  obtain ⟨es, hinv, hlen⟩ := fInv_exec hex [] h0
  simp only [List.nil_append] at hinv
  obtain ⟨hq, -, hH, happ, hpw, -, -⟩ := hinv
  have hne : es ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  have hcons : ∀ e ∈ es, ∀ f ∈ es, e.source = f.source → e.owner = f.owner := by
    intro e he f hf hs
    rw [pairwise_source_eq hpw he hf hs]
  have hnd : es.Nodup := hpw.imp (fun h1 h2 => h1 (by rw [h2]))
  exact ⟨es, (recognizes q es).2 ⟨hne, happ, hcons⟩, hnd, hlen, hq.symm, hH.symm⟩

/-! ### Examples and assembly -/

theorem examples : Examples := by
  unfold Examples
  decide

theorem targets : Targets :=
  ⟨recognizes, orderIndependent, netEffect, serializable, factorization, exactChecker, examples⟩

end PostSQLFix.Contracts.Batch.Proofs
