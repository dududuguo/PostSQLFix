import ScopeCTE.Scope
set_option autoImplicit false
namespace PostSQLFix.ScopeCTE.Scope.Proofs
open PostSQLFix.ScopeCTE.Scope

private lemma hits_eq_nil_iff (b : Block) (a : String) :
    hits b a = [] ↔ ∀ p ∈ b, p.1 ≠ a := by
  simp [hits, List.filter_eq_nil_iff]

private lemma silent_iff_hits (xs : Context) (a : String) :
    Silent xs a ↔ ∀ b ∈ xs, hits b a = [] := by
  simp only [Silent, hits_eq_nil_iff]

private lemma silent_nil (a : String) : Silent [] a := by
  simp [Silent]

private lemma silent_cons (b : Block) (xs : Context) (a : String) :
    Silent (b :: xs) a ↔ hits b a = [] ∧ Silent xs a := by
  simp [silent_iff_hits]

private lemma silent_append (xs ys : Context) (a : String) :
    Silent (xs ++ ys) a ↔ Silent xs a ∧ Silent ys a := by
  simp [silent_iff_hits, or_imp, forall_and]

private lemma all_isEmpty_iff_silent (xs : Context) (a : String) :
    xs.all (fun b => (hits b a).isEmpty) = true ↔ Silent xs a := by
  simp [List.all_eq_true, List.isEmpty_iff, silent_iff_hits]

private lemma resolve_append_silent (inner outer : Context) (a c : String)
    (h : Silent inner a) :
    resolve a c (inner ++ outer) = resolve a c outer := by
  induction inner with
  | nil => rfl
  | cons b bs ih =>
    rw [silent_cons] at h
    simp [resolve, h.1, ih h.2]

private lemma resolve_append_stop (inner ys zs : Context) (a c : String)
    (h : ¬ Silent inner a) :
    resolve a c (inner ++ ys) = resolve a c (inner ++ zs) := by
  induction inner with
  | nil => exact absurd (silent_nil a) h
  | cons b bs ih =>
    rw [silent_cons] at h
    cases hb : hits b a with
    | nil =>
      have hbs : ¬ Silent bs a := fun h' => h ⟨hb, h'⟩
      simp [resolve, hb, ih hbs]
    | cons p ps =>
      rcases p with ⟨_, s⟩
      cases ps with
      | nil => simp [resolve, hb]
      | cons q qs => simp [resolve, hb]

private lemma hits_fst_eq {b : Block} {a a' : String} {s : Source}
    (h : hits b a = [(a', s)]) : a' = a := by
  have hmem : (a', s) ∈ hits b a := by simp [h]
  simp only [hits, List.mem_filter, beq_iff_eq] at hmem
  exact hmem.2

private lemma lookupColumn_eq_bound_iff (s : Source) (c : String) (i : Nat) :
    lookupColumn s c = .bound i c ↔ s.role = i ∧ s.columns.count c = 1 := by
  unfold lookupColumn
  cases s.columns.count c with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ m => simp

private lemma resolve_replace_block (inner outer : Context) (b b' : Block) (a c : String)
    (h : hits b a = hits b' a) :
    resolve a c (inner ++ b :: outer) = resolve a c (inner ++ b' :: outer) := by
  induction inner with
  | nil =>
    simp only [List.nil_append, resolve, h]
  | cons x xs ih =>
    simp only [List.cons_append, resolve]
    cases hits x a with
    | nil => exact ih
    | cons p ps =>
      rcases p with ⟨_, s⟩
      cases ps <;> rfl

private lemma hits_cons (x : String) (s : Source) (siblings : Block) (a : String) :
    hits ((x, s) :: siblings) a =
      if x = a then (x, s) :: hits siblings a else hits siblings a := by
  simp [hits, List.filter_cons]

theorem exactResolution : ExactResolution := by
  intro xs a c i
  constructor
  · intro hres
    induction xs with
    | nil =>
      simp [resolve] at hres
    | cons b bs ih =>
      simp only [resolve] at hres
      cases hb : hits b a with
      | nil =>
        rw [hb] at hres
        obtain ⟨inner, b', outer, s, heq, hsil, hhits, hrole, hcnt⟩ := ih hres
        refine ⟨b :: inner, b', outer, s, ?_, ?_, hhits, hrole, hcnt⟩
        · simp [heq]
        · exact (silent_cons b inner a).2 ⟨hb, hsil⟩
      | cons p ps =>
        cases ps with
        | nil =>
          rcases p with ⟨a', s⟩
          rw [hb] at hres
          dsimp at hres
          have ha' : a' = a := hits_fst_eq hb
          rw [ha'] at hb
          obtain ⟨hrole, hcnt⟩ := (lookupColumn_eq_bound_iff s c i).1 hres
          exact ⟨[], b, bs, s, rfl, silent_nil a, hb, hrole, hcnt⟩
        | cons q qs =>
          rw [hb] at hres
          simp at hres
  · rintro ⟨inner, b, outer, s, rfl, hsil, hhits, hrole, hcnt⟩
    rw [resolve_append_silent inner (b :: outer) a c hsil]
    simp only [resolve, hhits]
    exact (lookupColumn_eq_bound_iff s c i).2 ⟨hrole, hcnt⟩

theorem shadowing : Shadowing := by
  intro inner b outer other a c hb
  by_cases hsil : Silent inner a
  · rw [resolve_append_silent inner (b :: outer) a c hsil,
        resolve_append_silent inner (b :: other) a c hsil]
    cases h : hits b a with
    | nil => exact absurd h hb
    | cons p ps =>
      rcases p with ⟨_, s⟩
      cases ps with
      | nil => simp [resolve, h]
      | cons q qs => simp [resolve, h]
  · exact resolve_append_stop inner (b :: outer) (b :: other) a c hsil

theorem alpha : Alpha := by
  intro inner siblings outer s old newName a c _hane_old hane hsib_old hnew
  have hsib_old' : hits siblings old = [] := ((silent_cons siblings [] old).1 hsib_old).1
  have hnew' := (silent_append inner (siblings :: outer) newName).1 hnew
  have hinner_new : Silent inner newName := hnew'.1
  have hsib_new : hits siblings newName = [] := ((silent_cons siblings outer newName).1 hnew'.2).1
  by_cases ha : a = old
  · subst a
    by_cases hsil : Silent inner old
    · have hall : inner.all (fun b => (hits b old).isEmpty) = true :=
        (all_isEmpty_iff_silent inner old).2 hsil
      have hren : renameUse inner old newName old = newName := by
        simp [renameUse, hall]
      rw [hren,
          resolve_append_silent inner (((newName, s) :: siblings) :: outer) newName c hinner_new,
          resolve_append_silent inner (((old, s) :: siblings) :: outer) old c hsil]
      simp [resolve, hits_cons, hsib_new, hsib_old']
    · have hall : inner.all (fun b => (hits b old).isEmpty) = false := by
        cases h : inner.all (fun b => (hits b old).isEmpty) with
        | false => rfl
        | true => exact absurd ((all_isEmpty_iff_silent inner old).1 h) hsil
      have hren : renameUse inner old newName old = old := by
        simp [renameUse, hall]
      rw [hren]
      exact resolve_append_stop inner (((newName, s) :: siblings) :: outer)
        (((old, s) :: siblings) :: outer) old c hsil
  · have hren : renameUse inner old newName a = a := by
      simp [renameUse, ha]
    rw [hren]
    apply resolve_replace_block
    simp [hits_cons, Ne.symm hane, Ne.symm ha]

theorem locality : Locality :=
  resolve_append_silent

theorem examples : Examples := by
  unfold Examples
  decide

theorem targets : Targets := ⟨exactResolution, shadowing, alpha, locality, examples⟩

end PostSQLFix.ScopeCTE.Scope.Proofs
