import Std
namespace MySQLCanonical

-- Bag semantics. Tagging with some distinguishes real NULL-valued rows
-- from a missing side. No deduplication of either input.
variable {L R : Type}
def leftRows (ok : L → R → Bool) (ls : List L) (rs : List R) :=
  ls.flatMap fun l =>
    let hits := rs.filter (ok l)
    if hits.isEmpty then [(some l,none)] else hits.map fun r => (some l,some r)

def rightRows (ok : L → R → Bool) (ls : List L) (r : R) : List (Option L × Option R) :=
  let hits := ls.filter fun l => ok l r
  if hits.isEmpty then [(none,some r)] else hits.map fun l => (some l,some r)

def anti (present : L → Bool) (p : Option L × Option R) :=
  !(p.1.any present)

theorem antiExact (ok : L → R → Bool) (present : L → Bool)
    (guard : ∀ l r, ok l r → present l) (ls : List L) (r : R) :
    (rightRows ok ls r).filter (anti present) =
      if ls.any (fun l => ok l r) then [] else [(none, some r)] := by
  have aux (xs : List L) (h : ∀ l ∈ xs, ok l r) :
      (xs.map fun l => (some l,some r)).filter (anti present) = [] := by
    induction xs with
    | nil => rfl
    | cons l xs ih =>
      have a := guard l r (h l (by simp))
      have b := ih (fun k hk => h k (by simp [hk]))
      simp [List.map_cons,b,show anti present (some l,some r) = false by simp [anti,a]]
  unfold rightRows
  have h := aux (ls.filter fun l => ok l r) (fun _ hl => (List.mem_filter.mp hl).2)
  have e : (ls.filter fun l => ok l r).isEmpty = !(ls.any fun l => ok l r) := by
    clear h
    induction ls with
    | nil => rfl
    | cons a as ih => cases t : ok a r <;> simp [t,ih]
  simp only [e]
  cases ls.any (fun l => ok l r) <;> simp [h,anti] at *

theorem fullBag (ok : L → R → Bool) (present : L → Bool)
    (guard : ∀ l r, ok l r → present l) (ls : List L) (rs : List R) :
    leftRows ok ls rs ++ (rs.flatMap (rightRows ok ls)).filter (anti present) =
    leftRows ok ls rs ++ rs.flatMap (fun r =>
      if ls.any (fun l => ok l r) then [] else [(none,some r)]) := by
  congr 1
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.filter_append,antiExact ok present guard,ih,List.flatMap_cons]

-- For a row in a partition, count the peer classes below and above it.
-- NULL is one class when present. COUNT(DISTINCT x) does not count it.
theorem ranks (lower higher classes : Nat) (nulls : Bool)
    (split : classes = lower + 1 + higher) :
    (lower + 1) + (higher + 1) - 1 - nulls.toNat = classes - nulls.toNat := by omega

-- Ordered peer-class indices, not raw values. Each class occurs once in
-- this list. The current row witnesses its class, even for a NULL value.
def below (i : Nat) (cs : List Nat) := (cs.filter (· < i)).length
def above (i : Nat) (cs : List Nat) := (cs.filter (i < ·)).length

theorem partition (i : Nat) (cs : List Nat) (nd : cs.Nodup) :
    cs.length = below i cs + (if i ∈ cs then 1 else 0) + above i cs := by
  unfold below above
  induction cs with
  | nil => simp
  | cons a cs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have eq := ih tail
    rcases Nat.lt_trichotomy a i with lt | rfl | gt
    · simp [lt,show ¬ i < a by omega,show i ≠ a by omega]
      split at * <;> omega
    · simp [fresh]
      simp [fresh] at eq
      omega
    · simp [gt,show ¬ a < i by omega,show i ≠ a by omega]
      split at * <;> omega

theorem denseCount (i : Nat) (cs : List Nat) (nd : cs.Nodup) (hi : i ∈ cs)
    (xs : List (Option Nat)) :
    (below i cs + 1) + (above i cs + 1) - 1 - (xs.any Option.isNone).toNat =
    cs.length - (xs.any Option.isNone).toNat := by
  apply ranks
  simpa [hi] using partition i cs nd

theorem nullClass (xs : List (Option Nat)) :
    (xs.any Option.isNone = true) ↔ (xs.filter Option.isSome).length < xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | none =>
      have h := List.length_filter_le Option.isSome xs
      simp
      omega
    | some a => simp [ih]

-- Approved token replacements do not edit the prefix or suffix.
theorem splice (pre post old replacement : List String) (i : Nat) :
    (pre ++ replacement ++ post)[pre.length + replacement.length + i]? =
    (pre ++ old ++ post)[pre.length + old.length + i]? := by
  simp [List.getElem?_append, Nat.add_assoc]
  have h (a b : Nat) : ¬ a + b < a := by omega
  simp [h]

#print axioms antiExact
#print axioms fullBag
#print axioms ranks
#print axioms partition
#print axioms denseCount
#print axioms nullClass
#print axioms splice
end MySQLCanonical
