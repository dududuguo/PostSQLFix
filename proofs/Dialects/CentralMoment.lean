import Std
namespace CentralMoment

-- Fixed-scale observations. The group mean is sum/n. Each squared
-- deviation below is scaled by n², so there is no rounded division.
def centered (n total x : Int) := (n*x-total)*(n*x-total)

theorem expansion (n s : Int) (xs : List Int) :
    (xs.map (centered n s)).sum =
      n*n*(xs.map (fun x => x*x)).sum - 2*n*s*xs.sum + xs.length*s*s := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, ih, centered]
    grind

-- A fraction is represented by a numerator and positive denominator.
-- VAR_POP has an extra factor n in the denominator. Multiplying back
-- by COUNT(x) restores SUM even if the user's divisor counts other rows.
def restore (v : Option (Nat × Nat)) (n : Nat) :=
  v.map fun p => (p.1*n, p.2)

def pop (ss scale n : Nat) :=
  if n = 0 then none else some (ss,scale*n)

theorem recovers (ss scale n d : Nat) (hn : n ≠ 0) (hs : 0 < scale) (hd : 0 < d) :
    ∃ a b, restore (pop ss scale n) n = some (a,b) ∧
      0 < b*d ∧ a*(scale*d) = ss*(b*d) := by
  refine ⟨ss*n,scale*n,by simp [restore,pop,hn],?_,?_⟩
  · exact Nat.mul_pos (Nat.mul_pos hs (Nat.pos_of_ne_zero hn)) hd
  · simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem allNull (scale : Nat) : restore (pop 0 scale 0) 0 = none := by
  simp [restore,pop]

-- Quoting a certified identifier leaves the decoded token sequence intact.
inductive Tok where
 | ident (name : String) (quoted : Bool)
 | other (text : String)
def protect (eligible : String → Bool) : Tok → Tok
 | .ident n b => .ident n (b || eligible n)
 | .other s => .other s
def decode : Tok → Bool × String
 | .ident n _ => (true,n)
 | .other s => (false,s)
theorem names (f : String → Bool) (xs : List Tok) :
    (xs.map (protect f)).map decode = xs.map decode := by
  induction xs with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [protect,decode,ih]

#print axioms expansion
#print axioms recovers
#print axioms allNull
#print axioms names
end CentralMoment
