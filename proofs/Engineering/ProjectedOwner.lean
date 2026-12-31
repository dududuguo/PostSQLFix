import Std
namespace ProjectedOwner

-- One table may occur several times. The catalog copy can be used only
-- when its interpretation at EVERY occurrence equals that occurrence's
-- local extension. No global authority may be derived from the copy.
abbrev Role := Nat
abbrev Table := Nat
abbrev Field := Nat
abbrev Attrs := Nat → List Field

def compatible (roles : List Role) (table : Role → Table) (edits overlay : Attrs) :=
  roles.all fun r => edits r == overlay (table r)

def appendFields (base added : Attrs) : Attrs := fun t => base t ++ added t

theorem atRole (rs : List Role) (table : Role → Table) (old edits added : Attrs)
    (h : compatible rs table edits added) (r : Role) (hr : r ∈ rs) :
    appendFields old added (table r) = old (table r) ++ edits r := by
  have role := (List.all_eq_true.mp h) r hr
  simp [appendFields, beq_iff_eq.mp role]

theorem publicOrder (rs : List Role) (table : Role → Table) (old edits added : Attrs)
    (h : compatible rs table edits added) (r : Role) (hr : r ∈ rs) :
    (appendFields old added (table r)).take (old (table r)).length = old (table r) := by
  rw [atRole _ _ _ _ _ h r hr, List.take_left]

theorem otherAlias (rs : List Role) (table : Role → Table) (edits added : Attrs)
    (h : compatible rs table edits added) (r s : Role) (hr : r ∈ rs) (hs : s ∈ rs)
    (same : table r = table s) : edits r = edits s := by
  have a := beq_iff_eq.mp ((List.all_eq_true.mp h) r hr)
  have b := beq_iff_eq.mp ((List.all_eq_true.mp h) s hs)
  rw [a,b,same]

theorem shadowed :
    compatible [0,1] (fun _ => 8) (fun i => if i == 0 then [3] else []) (fun _ => [3]) = false := by
  decide

-- The copied catalog may add fields. It introduces no keys, grants or FKs.
structure View where
  attrs : Attrs
  keys : List (Table × List Field)
  edges : List (Table × Table)
  rights : List Nat

def overlay (v : View) (a : Attrs) : View :=
  {v with attrs := appendFields v.attrs a}

theorem isolated (v : View) (a : Attrs) :
    (overlay v a).keys = v.keys ∧ (overlay v a).edges = v.edges ∧ (overlay v a).rights = v.rights :=
  ⟨rfl,rfl,rfl⟩

-- Use the alternate analysis only to reconstruct a grouping choice on
-- the same visible owner. Require the full concrete binding frame to match.
abbrev Key := Role × Field
structure Summary where
  owner : Nat
  keys : List Key

def refines (p : Nat) (shown mandatory : List Key) (x : Summary) :=
  x.owner == p && !x.keys.isEmpty && x.keys.all (shown.contains ·) &&
  mandatory.all (x.keys.contains ·)

theorem shownOnly (p : Nat) (a b : List Key) (x : Summary) (h : refines p a b x) :
    x.owner = p ∧ x.keys ≠ [] ∧ (∀ k ∈ x.keys, k ∈ a) ∧ (∀ k ∈ b, k ∈ x.keys) := by
  simpa [refines,List.all_eq_true,and_assoc] using h

theorem noHidden (p : Nat) (a b : List Key) (x : Summary) (k : Key)
    (added : k ∈ x.keys) (hidden : k ∉ a) : refines p a b x = false := by
  cases eq : refines p a b x with
  | false => rfl
  | true => exact False.elim (hidden ((shownOnly _ _ _ _ eq).2.2.1 k added))

theorem noDropped (p : Nat) (a b : List Key) (x : Summary) (k : Key)
    (required : k ∈ b) (absent : k ∉ x.keys) : refines p a b x = false := by
  cases eq : refines p a b x with
  | false => rfl
  | true => exact False.elim (absent ((shownOnly _ _ _ _ eq).2.2.2 k required))

#print axioms atRole
#print axioms publicOrder
#print axioms otherAlias
#print axioms shadowed
#print axioms isolated
#print axioms shownOnly
#print axioms noHidden
#print axioms noDropped
end ProjectedOwner
