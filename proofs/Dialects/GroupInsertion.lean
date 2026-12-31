import Std

namespace GroupInsertion

-- The parser provides candidate offsets. Only the GROUP BY fragment is new.
abbrev SQL := List Char

def put (x fragment : SQL) (pos : Nat) : SQL :=
  x.take pos ++ fragment ++ x.drop pos

def erase (y : SQL) (pos width : Nat) : SQL :=
  y.take pos ++ y.drop (pos + width)

theorem exactText (x f : SQL) (i : Nat) (hi : i ≤ x.length) :
    erase (put x f i) i f.length = x := by
  have h : (x.take i).length = i := by simp [List.length_take,hi]
  have eraseAll (a b c : SQL) : erase (a ++ b ++ c) a.length b.length = a ++ c := by
    unfold erase
    rw [← List.length_append, List.drop_left, List.append_assoc, List.take_left]
  simpa only [h,List.take_append_drop] using eraseAll (x.take i) f (x.drop i)

theorem untouched (x f : SQL) (i : Nat) :
    (x.take i).IsPrefix (put x f i) ∧ (x.drop i).IsSuffix (put x f i) := by
  exact ⟨⟨f ++ x.drop i, by simp [put]⟩,⟨x.take i ++ f,rfl⟩⟩

-- Reparse each insertion and compare with exactly the designated AST edit.
def choose (x f : SQL) (positions : List Nat) (check : SQL → Bool) : Option SQL :=
  (positions.find? (fun i => i ≤ x.length && check (put x f i))).map (put x f)

theorem sound (x f y : SQL) (ps : List Nat) (check : SQL → Bool)
    (ok : choose x f ps check = some y) :
    check y ∧ ∃ i ∈ ps, i ≤ x.length ∧ y = put x f i ∧ erase y i f.length = x := by
  unfold choose at ok
  obtain ⟨i,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  have hp := List.find?_some h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
  exact ⟨hp.2,i,List.mem_of_find?_eq_some h,hp.1,rfl,exactText x f i hp.1⟩

theorem reject (x f : SQL) (ps : List Nat) (check : SQL → Bool)
    (h : ∀ i ∈ ps, check (put x f i) = false) : choose x f ps check = none := by
  cases e : choose x f ps check with
  | none => rfl
  | some y =>
    obtain ⟨yes,i,mem,_,rfl,_⟩ := sound _ _ _ _ _ e
    simp [h i mem] at yes

-- Two surface spellings can normalize to one parser node but only one may
-- denote a built-in in the selected dialect.
inductive Spelling where
 | varPop
 | variancePop
 deriving DecidableEq

def parse (_ : Spelling) := 0
def builtin (s : Spelling) := s == .varPop

theorem normalizedMismatch :
    parse .varPop = parse .variancePop ∧ builtin .varPop ≠ builtin .variancePop := by decide

#print axioms exactText
#print axioms untouched
#print axioms sound
#print axioms reject
#print axioms normalizedMismatch
end GroupInsertion
