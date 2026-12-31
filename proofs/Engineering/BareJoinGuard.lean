/- A necessary structural condition for editing a bare ON reference.
   Parser, local resolution, column pairing and extraction of mandatory
   conjuncts are external premises. This is not a selectivity theorem. -/
set_option autoImplicit false
namespace BareJoinGuard

abbrev Role := Nat
structure Atom where
  changedUnknown : Bool
  refs : Nat
  owners : List Role
  deriving Repr

def needs (a : Atom) : Bool := a.changedUnknown && decide (2 ≤ a.refs)

def link (i : Role) (rs : List Role) : Bool :=
  rs.contains i && rs.any (· != i)

def allow (i : Role) (atoms : List Atom) (mandatory : List (List Role)) : Bool :=
  atoms.all (fun a => !needs a || link i a.owners) || mandatory.any (link i)

def Witness (i : Role) (rs : List Role) : Prop :=
  i ∈ rs ∧ ∃ r ∈ rs, r ≠ i

theorem link_spec (i : Role) (rs : List Role) : link i rs = true ↔ Witness i rs := by
  simp [link, Witness, List.any_eq_true, bne_iff_ne]

theorem exact_guard (i : Role) (xs : List Atom) (ms : List (List Role)) :
    allow i xs ms = true ↔
    (∀ a ∈ xs, needs a = true → Witness i a.owners) ∨ ∃ rs ∈ ms, Witness i rs := by
  simp only [allow, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, link_spec]
  have aux (a : Atom) : ((!needs a) = true ∨ Witness i a.owners) ↔
      (needs a = true → Witness i a.owners) := by
    cases needs a <;> simp
  simp only [aux]

theorem disconnected (i : Role) (xs : List Atom) (a : Atom) (ms : List (List Role))
    (ha : a ∈ xs) (hc : a.changedUnknown = true) (hn : 2 ≤ a.refs)
    (bad : ¬ Witness i a.owners) (missing : ∀ rs ∈ ms, ¬ Witness i rs) :
    allow i xs ms = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (exact_guard i xs ms).mp h with all | ⟨rs, hr, hw⟩
  · exact bad (all a ha (by simp [needs, hc, hn]))
  · exact missing rs hr hw

theorem filter_ok (i : Role) (xs : List Atom) (ms : List (List Role))
    (h : ∀ a ∈ xs, a.changedUnknown = true → a.refs < 2) :
    allow i xs ms = true := by
  apply (exact_guard i xs ms).mpr
  left
  intro a ha hn
  simp [needs] at hn
  exact False.elim (Nat.not_le_of_gt (h a ha hn.1) hn.2)

#guard !(allow 1 [⟨true,2,[0,0]⟩] [])
#guard !(allow 2 [⟨true,2,[0,1]⟩] [])
#guard allow 1 [⟨true,2,[0,1]⟩] []
#guard allow 1 [⟨true,2,[0,0]⟩] [[0,1]]
#guard allow 1 [⟨true,1,[0]⟩] []
#guard !(allow 1 [⟨true,2,[0,0]⟩,⟨false,2,[0,1]⟩] [])
#print axioms link_spec
#print axioms exact_guard
#print axioms disconnected
#print axioms filter_ok
end BareJoinGuard
