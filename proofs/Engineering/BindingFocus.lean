-- Adapter assumptions: image paths address the same tree position and
-- each nonempty menu has already passed the source frame. No commit authority.
namespace BindingFocus

def witness (eq : Bool) (peer said : Option (String × String)) : Bool :=
  eq && peer.isSome && peer == said

theorem exact (eq : Bool) (peer said : Option (String × String)) :
    witness eq peer said = true ↔
    eq = true ∧ ∃ r, peer = some r ∧ said = some r := by
  cases peer <;> cases said <;> simp [witness] <;> grind

structure Hint where
  block : Nat
  ref : String
  choices : List String

def ready (h : Hint) := !h.choices.isEmpty

def focus (hs : List Hint) : List Hint :=
  hs.filter ready ++ hs.filter (fun h => !ready h)

theorem preserves (hs : List Hint) : (focus hs).Perm hs := by
  induction hs with
  | nil => simp [focus]
  | cons h hs ih =>
    cases e : ready h
    · simp only [focus, List.filter_cons, e, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact (List.perm_middle.trans (ih.cons h))
    · simpa [focus, e] using ih.cons h

theorem priority (hs : List Hint) :
    (focus hs).filter ready = hs.filter ready := by
  simp [focus, List.filter_filter]

theorem stableRest (hs : List Hint) :
    (focus hs).filter (fun h => !ready h) = hs.filter (fun h => !ready h) := by
  simp [focus, List.filter_filter]

#print axioms exact
#print axioms preserves
#print axioms priority
#print axioms stableRest
end BindingFocus
