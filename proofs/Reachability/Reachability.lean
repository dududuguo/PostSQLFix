import PathReplay

/-!
Bounded counterfactuals at a committed prefix. A commit and its sibling
are tested at the SAME cursor, before the observed edge consumes its slot.
Rejected attempts before this cursor remain charged. Alternative searches
are separate experiments, never transferable paid work in a live session.
-/
set_option autoImplicit false
namespace PostSQLFix.Repairability.Reach
open AbstractAC
variable {I Q F R L V : Type} [DecidableEq F] (d : Domain I Q F R L V)

inductive Prefix : List Q → Q → List (Offer I Q R) → List Q → Q → Prop
  | stop {h q} : Prefix h q [] h q
  | step {h q p xs h' t} : Edge d h q p → faults d p.target ≠ ∅ →
      Prefix (q :: h) p.target xs h' t → Prefix h q (p :: xs) h' t

theorem graft {h h' : List Q} {q t : Q} {xs ys : List (Offer I Q R)} {sql}
    (pre : Prefix d h q xs h' t) (tail : Path d h' t ys sql) :
    Path d h q (xs ++ ys) sql := by
  induction pre with
  | stop => exact tail
  | step e dirty _ ih => exact Path.step e dirty (ih tail)

def Live (past : List Q) (q : Q) (fuel : Nat) :=
  ∃ xs sql, xs.length ≤ fuel ∧ Path d past q xs sql

/-- fuel counts remaining commits, including the choice under comparison.
    The first attempt at this cursor still has to be payable. -/
def Via (past : List Q) (q : Q) (fuel : Nat) (p : Offer I Q R) :=
  ∃ xs sql, 1 + xs.length ≤ fuel ∧ Path d past q (p::xs) sql

theorem after_choice (h : List Q) (q : Q) (n : Nat) (p : Offer I Q R) :
    Via d h q (n+1) p ↔ Edge d h q p ∧
      (Final d p.target ∨ (faults d p.target ≠ ∅ ∧ Live d (q::h) p.target n)) := by
  constructor
  · rintro ⟨xs,sql,bound,path⟩
    cases path with
    | last e fin => exact ⟨e,Or.inl fin⟩
    | step e dirty more => exact ⟨e,Or.inr ⟨dirty,_,_,by omega,more⟩⟩
  · rintro ⟨e,fin|⟨dirty,xs,sql,bound,path⟩⟩
    · exact ⟨[],_,by simp,Path.last e fin⟩
    · exact ⟨xs,sql,by omega,Path.step e dirty path⟩

theorem wrong_first {h : List Q} {q : Q} {n : Nat} {p alt : Offer I Q R}
    (blocked : ¬ Via d h q n p) (win : Via d h q n alt) :
    p ≠ alt ∧ Live d h q n := by
  constructor
  · rintro rfl; exact blocked win
  · obtain ⟨xs,sql,bound,path⟩ := win
    exact ⟨_,sql,by rw [List.length_cons]; omega,path⟩

/-- The historical cap and depth must both fit. A witness can be replayed
    by choosing its first proposal in each new state. No second chance at
    an exhausted parent, even if it has legal children. -/
def Room (k cap depth spent used commits fuel : Nat) : Prop :=
  used < k ∧ spent + fuel ≤ cap ∧ commits + fuel ≤ depth

theorem repair_from_sibling {h : List Q} {q : Q} {xs : List (Offer I Q R)}
    {n spent used depth : Nat} {p : Offer I Q R}
    (start : Entry d) (pre : Prefix d [] d.root xs h q)
    (paid : xs.length ≤ spent)
    (room : Room d.k d.limit depth spent used xs.length n) (live : Via d h q n p) :
    ∃ ys sql, (xs ++ p::ys).length ≤ depth ∧
      spent + 1 + ys.length ≤ d.limit ∧ Path d [] d.root (xs ++ p::ys) sql ∧ Repairable d sql := by
  obtain ⟨ys,sql,len,path⟩ := live
  obtain ⟨hk,total,steps⟩ := room
  have ok := graft d pre path
  have eq : (xs ++ p::ys).length = xs.length + (ys.length + 1) := by simp
  exact ⟨ys,sql,by omega,by omega,ok,start,by omega,_,by omega,ok⟩

variable [DecidableEq I] [DecidableEq Q] [DecidableEq R] (a : Adapter d) (g : Search d)

theorem suffix_exact {h : List Q} {q : Q} {r : Finset F}
    (faith : Faithful d a) (coverage : Adequate d g) (supported : d.supported q = true)
    (retired : Tracks d h q r) (n : Nat) :
    (explorePaths d a g n q h.length r).Nonempty ↔ Live d h q n := by
  constructor
  · rintro ⟨sql,found⟩
    obtain ⟨xs,bound,path⟩ := found_path d a g faith.rules n retired found
    exact ⟨xs,sql,bound,path⟩
  · rintro ⟨xs,sql,bound,path⟩
    exact ⟨sql,path_found d a g faith.rules coverage path supported retired n bound⟩

/-- A positive alternative alone is insufficient for causal attribution. -/
inductive Verdict where
  | continuation | lost | alternative | unknown
  deriving DecidableEq, Repr

def classify (same sibling complete : Bool) : Verdict :=
  if same then .continuation else if sibling then
    if complete then .lost else .alternative
  else .unknown

theorem lost_iff (x y c : Bool) :
    classify x y c = .lost ↔ x = false ∧ y = true ∧ c = true := by
  cases x <;> cases y <;> cases c <;> decide

theorem lost_sound {h : List Q} {q : Q} {r : Finset F} {p alt : Offer I Q R} {n : Nat}
    (faith : Faithful d a) (coverage : Adequate d g) (retired : Tracks d h q r)
    (edge : Edge d h q p) (dirty : faults d p.target ≠ ∅)
    (empty : explorePaths d a g n p.target (h.length+1) (advance d r q p.target) = ∅)
    (other : Via d h q (n+1) alt) :
    ¬ Via d h q (n+1) p ∧ p ≠ alt ∧ Live d h q (n+1) := by
  have blocked : ¬ Via d h q (n+1) p := by
    intro can
    rcases ((after_choice d h q n p).mp can).2 with done|⟨_,cont⟩
    · exact dirty done.1
    · have next := tracks_step d retired ((disjoint_iff d retired).mpr edge.2.2.2.2.2)
      have existsPath := (suffix_exact d a g faith coverage edge.2.1 next n).mpr cont
      change (explorePaths d a g n p.target (h.length+1) (advance d r q p.target)).Nonempty at existsPath
      rw [empty] at existsPath
      exact Finset.not_nonempty_empty existsPath
  exact ⟨blocked,wrong_first d blocked other⟩

#check graft
#print axioms graft
#check after_choice
#print axioms after_choice
#check wrong_first
#print axioms wrong_first
#check repair_from_sibling
#print axioms repair_from_sibling
#check suffix_exact
#print axioms suffix_exact
#check lost_iff
#print axioms lost_iff
#check lost_sound
#print axioms lost_sound

end PostSQLFix.Repairability.Reach
