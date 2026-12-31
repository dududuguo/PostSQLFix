import Std
namespace ForeignSlot

-- Natural numbers stand for catalog identities, not the spelling of a key.
-- A path in a diagnostic is oriented from the current owner to the supplying role.
abbrev EndPoint := Nat × Nat
abbrev Link := EndPoint × EndPoint
structure Catalog where
  singles : List Link
  primary : Nat → List Nat
  supports : Link → Bool

def edge (c : Catalog) (l : Link) :=
  c.singles.contains l && c.supports l

def usable (c : Catalog) (l : Link) :=
  l.1.1 != l.2.1 && c.primary l.2.1 == [l.2.2] &&
  (edge c l || edge c l.swap)

theorem rightKey (c : Catalog) (l : Link) (h : usable c l) :
    l.1.1 ≠ l.2.1 ∧ c.primary l.2.1 = [l.2.2] ∧
    ((l ∈ c.singles ∧ c.supports l) ∨ (l.swap ∈ c.singles ∧ c.supports l.swap)) := by
  simpa [usable,edge,and_assoc] using h

-- keys are the non-NULL identifiers of the lookup relation, normalized
-- under the comparison used by the actual join.
def hits (k : Option Nat) (ks : List Nat) :=
  match k with
  | none => 0
  | some a => ks.count a

theorem functional (ks : List Nat) (unique : ks.Nodup) (k : Option Nat) :
    hits k ks ≤ 1 := by
  cases k with
  | none => simp [hits]
  | some a =>
    change ks.count a ≤ 1
    induction ks with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
      by_cases hx : x = a
      · subst x
        simp [List.count_eq_zero_of_not_mem fresh]
      · simpa [List.count_cons,hx] using ih tail

theorem bag (ks : List Nat) (unique : ks.Nodup) (xs : List (Option Nat)) :
    (xs.flatMap fun k => List.replicate (max 1 (hits k ks)) k) = xs := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have h := Nat.max_eq_left (functional ks unique k)
    rw [List.flatMap_cons, h, ih]
    rfl

-- Even a genuine FK to the source does not certify its inverse. A primary
-- key (port, host) permits two records matching one port.
def reverseOnly : Catalog :=
  ⟨[((2,8),(1,3))],fun t => if t == 2 then [8,9] else [3],fun _ => true⟩
theorem fanout :
    edge reverseOnly ((2,8),(1,3)) ∧ ¬usable reverseOnly ((1,3),(2,8)) ∧
    hits (some 7) [7,7] = 2 := by decide

structure Site where
  origin : Nat
  attr : Nat
  paths : List (List Link)
  direct : List (List Link)
structure Receipt where
  link : Link
  field : Nat
  rows : Nat
  joined : Nat
  linked : Nat
  populated : Nat

def eligible (c : Catalog) (s : Site) (r : Receipt) :=
  usable c r.link && s.origin == r.link.1.1 && s.attr == r.field &&
  (s.paths ++ s.direct).contains [r.link] &&
  0 < r.populated && r.populated ≤ r.linked && r.linked ≤ r.rows && r.rows == r.joined

theorem exactGrant (c : Catalog) (s : Site) (r : Receipt) (h : eligible c s r) :
    usable c r.link ∧ s.origin = r.link.1.1 ∧ s.attr = r.field ∧
    ([r.link] ∈ s.paths ∨ [r.link] ∈ s.direct) ∧
    0 < r.populated ∧ r.populated ≤ r.linked ∧ r.linked ≤ r.rows ∧ r.rows = r.joined := by
  simpa [eligible,and_assoc] using h

theorem missingPath (c : Catalog) (s : Site) (r : Receipt)
    (h : [r.link] ∉ s.paths) (g : [r.link] ∉ s.direct) : eligible c s r = false := by
  simp [eligible,h,g]

theorem noEvidence (c : Catalog) (s : Site) (r : Receipt) (h : r.populated = 0) :
    eligible c s r = false := by simp [eligible,h]

-- This operation is an additional terminal proposal. Existing menus and
-- early drafts have priority. An explicit refusal of the new option ends it.
def window (used limit : Nat) (stopped pending : Bool) :=
  used < limit && (stopped || (used == 4 && limit == 5 && !pending))

def accept (c : Catalog) (xs : List (Site × Receipt)) (choice : Nat)
    (same confirmed clean history executed : Bool) :=
  !xs.isEmpty && xs.all (fun x => eligible c x.1 x.2) &&
  choice == 1 && same && confirmed && clean && history && executed

theorem close (c : Catalog) (xs : List (Site × Receipt)) (v : Nat)
    (s m q h e : Bool) (ok : accept c xs v s m q h e) :
    xs ≠ [] ∧ (∀ x ∈ xs, eligible c x.1 x.2) ∧ v = 1 ∧ s ∧ m ∧ q ∧ h ∧ e := by
  simpa [accept,List.all_eq_true,and_assoc] using ok

theorem recheck (c : Catalog) (xs : List (Site × Receipt)) (v : Nat)
    (s m q h e : Bool) (ok : accept c xs v s m q h e) (x : Site × Receipt) (hx : x ∈ xs) :
    c.primary x.2.link.2.1 = [x.2.link.2.2] := by
  have granted := (close _ _ _ _ _ _ _ _ ok).2.1 x hx
  exact (rightKey _ _ (exactGrant _ _ _ granted).1).2.1

theorem priority (u k : Nat) (p : Bool) (h : window u k false p) :
    u = 4 ∧ k = 5 ∧ p = false := by
  simp [window] at h
  grind

theorem bounded (u k : Nat) (d p : Bool) (h : window u k d p) :
    u + 1 ≤ k := by
  simp [window] at h
  omega

#print axioms rightKey
#print axioms functional
#print axioms bag
#print axioms fanout
#print axioms exactGrant
#print axioms missingPath
#print axioms noEvidence
#print axioms close
#print axioms recheck
#print axioms priority
#print axioms bounded

-- The companion oracle supplies the corresponding real FormalSchema, FK
-- diagnostic and SELECT, and runs proposal on the resulting receipt.
def vector (n : Nat) : Bool :=
  let flag := n.testBit
  let l : Link := ((1,3),(2,8))
  let key := if flag 0 then l else l.swap
  let c : Catalog := ⟨if flag 1 then [] else [key],
    fun _ => if flag 2 then [8,9] else [8],fun _ => !flag 3⟩
  let route := if flag 4 then [l,l.swap] else [l]
  let s : Site := ⟨1, if flag 5 then 6 else 5,
    if flag 6 then [[l.swap]] else [route], if flag 6 then [route] else []⟩
  let r : Receipt := ⟨l,5,3,if flag 7 then 4 else 3,2,
    if flag 8 then 0 else if flag 9 then 1 else 2⟩
  eligible c s r

def vectors := (List.range 1024).map (fun i => if vector i then '1' else '0')
end ForeignSlot

def main : IO Unit := IO.println (String.ofList ForeignSlot.vectors)
