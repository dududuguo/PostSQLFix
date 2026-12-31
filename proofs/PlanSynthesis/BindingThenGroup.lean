import Std
namespace BindingThenGroup

-- The old diagnostic only establishes an owner, never a list of writable
-- keys. Reanalyse the authorized projection at that owner on every attempt.
abbrev Path := List Nat
abbrev SQL := Nat
structure Report where
  owner : Path
  input : Nat
  deriving DecidableEq
structure Plan where
  text : SQL
  changed : Option Path
  deriving DecidableEq

def route (owner : Path) (observed : List Report) (projected : SQL)
    (rebuild : List Report → Option (Path × SQL)) : Option Plan :=
  match observed with
  | [] => some ⟨projected,none⟩
  | a::as =>
    if (a::as).all (fun r => r.owner == owner) then
      match rebuild (a::as) with
      | some (p,y) => if p = owner then some ⟨y,some p⟩ else none
      | none => none
    else none

theorem vanished (p : Path) (x : SQL) (f) :
    route p [] x f = some ⟨x,none⟩ := rfl

theorem newOnly (p : Path) (rs : List Report) (x : SQL) (f) (w : Plan)
    (h : route p rs x f = some w) (hne : rs ≠ []) :
    (∀ r ∈ rs, r.owner = p) ∧ w.changed = some p ∧ f rs = some (p,w.text) := by
  cases rs with
  | nil => contradiction
  | cons a rest =>
    simp only [route] at h
    split at h
    · rename_i ho
      split at h
      · split at h
        · simp only [List.all_eq_true,beq_iff_eq] at ho
          grind
        · contradiction
      · contradiction
    · contradiction

theorem unchangedScope (p : Path) (rs : List Report) (x : SQL) (f) (w : Plan)
    (h : route p rs x f = some w) : w.changed = none ∨ w.changed = some p := by
  by_cases e : rs = []
  · subst rs; simp [route] at h; exact Or.inl (by rw [← h])
  · exact Or.inr (newOnly p rs x f w h e).2.1

theorem mixedOwner (p : Path) (rs : List Report) (x : SQL) (f)
    (other : ∃ r ∈ rs, r.owner ≠ p) : route p rs x f = none := by
  cases h : route p rs x f with
  | none => rfl
  | some w =>
    obtain ⟨r,hr,hp⟩ := other
    have hn : rs ≠ [] := by intro e; simp [e] at hr
    exact False.elim (hp ((newOnly _ _ _ _ _ h hn).1 r hr))

structure State where
  sql : SQL
  active : List Nat
  history : List Nat
  used : Nat
  deriving DecidableEq
structure Check where
  sameTip : Bool
  authenticated : Bool
  exactPlan : Bool
  clean : Bool
  executed : Bool
  vote : Nat

def ok (s : State) (c : Check) :=
  !s.active.isEmpty && c.sameTip && c.authenticated && c.exactPlan &&
  c.vote == 1 && c.clean && c.executed

-- One vote covers both edits. The projection is never installed separately.
-- A rejected attempt consumes a slot without retiring any error.
def finish (s : State) (k : Nat) (w : Plan) (c : Check) : State :=
  if s.used < k then
    if ok s c then ⟨w.text,[],s.history ++ s.active,s.used+1⟩
    else {s with used := s.used+1}
  else s

theorem exhausted (s : State) (k : Nat) (w : Plan) (c : Check)
    (h : k ≤ s.used) : finish s k w c = s := by simp [finish,Nat.not_lt.mpr h]

theorem rollback (s : State) (k : Nat) (w : Plan) (c : Check) (h : ok s c = false) :
    (finish s k w c).sql = s.sql ∧ (finish s k w c).history = s.history ∧
    (finish s k w c).active = s.active := by
  unfold finish
  split <;> simp [h]

theorem committed (s : State) (k : Nat) (w : Plan) (c : Check)
    (h : (finish s k w c).sql ≠ s.sql) :
    c.vote = 1 ∧ c.sameTip ∧ c.authenticated ∧ c.exactPlan ∧ c.clean ∧ c.executed ∧
    (finish s k w c).sql = w.text ∧ (finish s k w c).history = s.history ++ s.active ∧
    (finish s k w c).active.length < s.active.length ∧ (finish s k w c).used = s.used + 1 ∧
    (finish s k w c).used ≤ k := by
  have budget : s.used < k := Nat.lt_of_not_le fun h' =>
    h (by rw [exhausted _ _ _ _ h'])
  have grant : ok s c = true := by
    cases g : ok s c with
    | false => exact False.elim (h (rollback _ _ _ _ g).1)
    | true => rfl
  simp [finish,budget,grant]
  simp [ok] at grant
  grind

theorem noImplicitVote (s : State) (c : Check) (h : c.vote ≠ 1) :
    ok s c = false := by simp [ok,h]

theorem oldKeysNotAuthority :
    let old : Report := ⟨[],1⟩
    let fresh : Report := ⟨[],2⟩
    let f := fun xs : List Report => if xs == [fresh] then some ([],8) else none
    route [] [old] 7 f = none ∧ route [] [fresh] 7 f = some ⟨8,some []⟩ := by decide

#print axioms vanished
#print axioms newOnly
#print axioms unchangedScope
#print axioms mixedOwner
#print axioms exhausted
#print axioms rollback
#print axioms committed
#print axioms noImplicitVote
#print axioms oldKeysNotAuthority
end BindingThenGroup
