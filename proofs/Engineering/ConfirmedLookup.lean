import Std
namespace ConfirmedLookup

/- A receipt is measured by LEFT JOIN on a fixed snapshot. One list per
   source occurrence, one Boolean per matching target, true for a populated
   requested field. Unmatched occurrences still produce a NULL-extended row.
   Equality semantics and the mapping from physical roles to the profiled
   key are checked by the adapter. -/

abbrev Rows := List (List Bool)

def joined (xs : Rows) := (xs.map (fun ys => max 1 ys.length)).sum
def hits (xs : Rows) := (xs.map List.length).sum
def filled (xs : Rows) := (xs.map (fun ys => (ys.filter id).length)).sum

theorem bounds (xs : Rows) :
    xs.length ≤ joined xs ∧ hits xs ≤ joined xs ∧ filled xs ≤ hits xs := by
  induction xs with
  | nil => simp [joined,hits,filled]
  | cons y ys ih =>
    have cut : (y.filter id).length ≤ y.length := List.length_filter_le _ _
    simp only [joined,hits,filled,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

theorem exactCounts (xs : Rows) :
    (joined xs = xs.length ∧ hits xs = xs.length ∧ filled xs = xs.length) ↔
    ∀ row ∈ xs, row = [true] := by
  induction xs with
  | nil => simp [joined,hits,filled]
  | cons y ys ih =>
    rw [List.forall_mem_cons, ← ih]
    have tail := bounds ys
    have cut : (y.filter id).length ≤ y.length := List.length_filter_le _ _
    simp only [joined,hits,filled,List.length_cons,List.map_cons,List.sum_cons] at *
    constructor
    · intro ok
      have one : y.length = 1 := by omega
      have yes : (y.filter id).length = 1 := by omega
      refine ⟨?_,by omega⟩
      match y with
      | [] => simp at one
      | [false] => simp at yes
      | [true] => rfl
      | _::_::_ => simp at one
    · rintro ⟨rfl,rest⟩
      simp at *
      omega

-- A row-level lookup retains the input occurrence even when two source
-- rows share a key. No DISTINCT on the left is justified.
def project {R : Type} (matchRows : R → List Bool) (rs : List R) :=
  rs.flatMap fun r => (matchRows r).map fun _ => r

theorem sameBag {R : Type} (matchRows : R → List Bool) (rs : List R)
    (ok : ∀ r ∈ rs, matchRows r = [true]) : project matchRows rs = rs := by
  induction rs with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at ok
    change (matchRows a).map (fun _ => a) ++ project matchRows l = _
    rw [ok.1, ih ok.2]
    rfl

structure Receipt (K : Type) where
  route : K
  canonical : Bool
  rows : Nat
  joined : Nat
  matched : Nat
  populated : Nat

def complete {K : Type} (r : Receipt K) : Bool :=
  r.canonical && r.rows > 0 && r.rows == r.joined && r.rows == r.matched && r.rows == r.populated

def measured {K : Type} (k : K) (canonical : Bool) (xs : Rows) : Receipt K :=
  ⟨k,canonical,xs.length,joined xs,hits xs,filled xs⟩

theorem measuredIff {K : Type} (k : K) (flag : Bool) (xs : Rows) :
    complete (measured k flag xs) = true ↔
      flag = true ∧ 0 < xs.length ∧ ∀ row ∈ xs, row = [true] := by
  rw [← exactCounts]
  simp [complete, measured, and_assoc]
  intro _ _
  constructor <;> rintro ⟨j,m,p⟩ <;> exact ⟨j.symm,m.symm,p.symm⟩

variable {P K : Type} [DecidableEq P] [DecidableEq K]

-- P includes the block, alias, reference, all qualifications and the
-- concrete plan. K contains the source, key pair, target and field.
def choose (key : P → K) (safe : Bool) (menu live : List P)
    (receipts : List (Receipt K)) : Option P :=
  match menu,live,receipts with
  | [p],[q],[r] =>
    if safe && p == q && key p == r.route && complete r then some p else none
  | _,_,_ => none

theorem exactChoice (key : P → K) (safe : Bool) (a b : List P) (rs : List (Receipt K)) (p : P) :
    choose key safe a b rs = some p ↔
      safe = true ∧ a = [p] ∧ b = [p] ∧
      ∃ r, rs = [r] ∧ key p = r.route ∧ complete r = true := by
  match a,b,rs with
  | [x],[y],[r] =>
    simp only [choose]
    split
    · rename_i h
      simp [and_assoc] at h
      obtain ⟨hs,rfl,hk,hc⟩ := h
      constructor
      · intro e
        cases e
        exact ⟨hs,rfl,rfl,r,rfl,hk,hc⟩
      · simp
        intro _ f _ _
        exact f
    · rename_i h
      simp only [reduceCtorEq,false_iff]
      rintro ⟨hs,hx,hy,z,hz,hk,hc⟩
      cases hx
      cases hy
      cases hz
      simp [hs,hk,hc] at h
  | [],_,_ | _::_::_,_,_ | [_],[],_ | [_],_::_::_,_
  | [_],[_],[] | [_],[_],_::_::_ => simp [choose]

theorem subset (key : P → K) {safe : Bool} {a b : List P} {rs : List (Receipt K)} {p : P}
    (ok : choose key safe a b rs = some p) : p ∈ a ∧ p ∈ b := by
  obtain ⟨_,rfl,rfl,_⟩ := (exactChoice key safe a b rs p).mp ok
  simp

theorem noStale (key : P → K) (safe : Bool) (a b : List P) (rs : List (Receipt K))
    (ne : a ≠ b) : choose key safe a b rs = none := by
  cases h : choose key safe a b rs with
  | none => rfl
  | some p =>
    obtain ⟨_,ha,hb,_⟩ := (exactChoice key safe a b rs p).mp h
    exact False.elim (ne (ha.trans hb.symm))

theorem noAmbiguity (key : P → K) (safe : Bool) (p q : P) (tail : List P)
    (rs : List (Receipt K)) : choose key safe (p::q::tail) [p] rs = none := by
  simp [choose]

theorem duplicateBalancesMiss :
    hits [[true,true],[]] = 2 ∧ filled [[true,true],[]] = 2 ∧
    complete (measured 0 true [[true,true],[]]) = false := by decide

theorem nullIsNotEvidence : complete (measured 0 true [[true],[false]]) = false := by decide

theorem positive :
    choose id true [2] [2] [measured 2 true [[true],[true]]] = some 2 := by decide

#print axioms bounds
#print axioms exactCounts
#print axioms sameBag
#print axioms measuredIff
#print axioms exactChoice
#print axioms subset
#print axioms noStale
#print axioms noAmbiguity
#print axioms duplicateBalancesMiss
#print axioms nullIsNotEvidence
#print axioms positive
end ConfirmedLookup
