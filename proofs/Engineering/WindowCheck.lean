import Proofs.Contracts.Lookup
import Lean.Data.Json
/-!
  A differential check for the SQL-to-IR boundary. Each even token denotes
  an interned AST symbol. Odd 2*i+1 is an outer reference to export i.
  Input order and duplicate labels are significant. This checks expression
  transport, not equality of SQL results across a rewrite of an invalid query.
-/
set_option autoImplicit false
namespace WindowCheck

abbrev Code := List Nat
abbrev Outputs := List (String × Code)

def expand (slots : List Code) : Code → Option Code
  | [] => some []
  | t :: ts => do
    let head ← if t % 2 = 0 then some [t] else slots[t / 2]?
    let tail ← expand slots ts
    return head ++ tail

def restore (slots : List Code) : Outputs → Option Outputs
  | [] => some []
  | (l, e) :: more => do
    let v ← expand slots e
    let vs ← restore slots more
    return (l, v) :: vs

def check (before : Outputs) (slots : List Code) (after : Outputs) : Bool :=
  decide (restore slots after = some before)

def Each (s : List Code) : Outputs → Outputs → Prop
  | [], [] => True
  | (l,x)::xs, (m,y)::ys => m = l ∧ expand s y = some x ∧ Each s xs ys
  | _,_ => False

theorem exact (before : Outputs) (slots : List Code) (after : Outputs) :
    check before slots after = true ↔ Each slots before after := by
  simp only [check, decide_eq_true_eq]
  induction after generalizing before with
  | nil => cases before <;> simp [restore, Each]
  | cons h t ih =>
    obtain ⟨m,y⟩ := h
    cases before with
    | nil => simp [restore, Each, Option.bind_eq_some_iff]
    | cons b bs =>
      obtain ⟨l,x⟩ := b
      simp [restore, Each, Option.bind_eq_some_iff]
      grind

theorem labels {a b : Outputs} {s : List Code} (h : check a s b = true) :
    b.map Prod.fst = a.map Prod.fst := by
  rw [exact] at h
  induction b generalizing a with
  | nil => cases a <;> simp_all [Each]
  | cons y ys ih =>
    cases a with
    | nil => simp [Each] at h
    | cons x xs =>
      simp only [Each] at h
      simp [h.1, ih h.2.2]

theorem liveSlot {slots : List Code} {x y : Code} (h : expand slots y = some x) :
    ∀ i ∈ y, i % 2 ≠ 0 → i / 2 < slots.length := by
  induction y generalizing x with
  | nil => simp
  | cons n ns ih =>
    intro i hi hodd
    rcases List.mem_cons.mp hi with rfl | hi
    · by_contra hbad
      have ho := List.getElem?_eq_none (Nat.le_of_not_gt hbad)
      simp [expand, hodd, ho] at h
    · cases ht : expand slots ns with
      | none =>
        cases ha : slots[n / 2]? <;> by_cases he : n % 2 = 0 <;> simp_all [expand]
      | some v => exact ih ht i hi hodd

theorem fixedSource {a a' b : Outputs} {s : List Code}
    (h : check a s b = true) (h' : check a' s b = true) : a = a' := by
  simp only [check, decide_eq_true_eq] at *
  exact Option.some.inj (h.symm.trans h')

open PostSQLFix.Contracts.Lookup
/-- The profile was taken on the base relation. An existing JOIN, WHERE
    or grouping may leave an arbitrary bag of copies of reachable keys.
    For nullable sides of a prior JOIN, new NULL keys also preserve the bag. -/
theorem anchorBag {L R A K : Type} [DecidableEq K] (lk : L → Option K)
    (rk : R → Option K) (ak : A → Option K) (ls : List L) (rs : List R) (as : List A)
    (card : (leftJoin lk rk ls rs).length = ls.length)
    (origin : ∀ a ∈ as, ak a = none ∨ ∃ l ∈ ls, lk l = ak a) :
    (leftJoin ak rk as rs).map Prod.fst = as ∧
    ∀ p : A → Bool, ((leftJoin ak rk as rs).filter (fun x => p x.1)).map Prod.fst = as.filter p := by
  have base := (Proofs.exactCardinality lk rk ls rs).mpr card
  have ok : safe ak rk as rs = true := by
    apply List.all_eq_true.mpr
    intro a ha
    rcases origin a ha with hn | ⟨l,hl,he⟩
    · simp [hn, Proofs.nullNeverMatches rk rs]
    · rw [← he]
      exact List.all_eq_true.mp base l hl
  exact ⟨Proofs.preserveLeftBag ak rk as rs ok, fun p => Proofs.preserveFilteredBag ak rk as rs p ok⟩

#print axioms exact
#print axioms labels
#print axioms liveSlot
#print axioms fixedSource
#print axioms anchorBag

structure Case where
  before : Outputs
  slots : List Code
  after : Outputs
  expected : Bool
  deriving Lean.FromJson
end WindowCheck

def main (args : List String) : IO Unit := do
  if let [file] := args then
    let data ← IO.FS.readFile file
    let json ← IO.ofExcept (Lean.Json.parse data)
    let cases ← IO.ofExcept (Lean.fromJson? (α := Array WindowCheck.Case) json)
    let mut yes := 0
    for x in cases do
      let ok := WindowCheck.check x.before x.slots x.after
      unless ok == x.expected do
        throw (IO.userError s!"window certificate disagreement at case {yes}")
      if ok then yes := yes + 1
    unless yes > 0 && yes < cases.size do
      throw (IO.userError "need both positive and negative cases")
    IO.println s!"PASS {yes} positive and {cases.size-yes} negative window checks"
  else
    throw (IO.userError "expected a JSON fixture file")
