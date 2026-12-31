import Extensions.Binding

/-! Atomic plans for the qualifier-only fragment. No changes to the original
    singleton gate. We compare this new checker against sequential execution. -/
set_option autoImplicit false
namespace PostSQLFix.Contracts.Batch
open PostSQLFix.Binding

def compatible (a b : Edit) : Bool :=
  decide (a.source ≠ b.source ∨ a.owner = b.owner)

def check (q : Query) (es : List Edit) : Bool :=
  !es.isEmpty && es.all (fun e => (choices q).contains e &&
    es.all (fun other => compatible e other))

def applyAll (q : Query) (es : List Edit) : Query :=
  es.foldl applyEdit q

def keys (es : List Edit) : Finset Key :=
  (es.map (fun e => Key.unbound e.source)).toFinset

def Legal (q : Query) (es : List Edit) : Prop :=
  es ≠ [] ∧ (∀ e ∈ es, Applicable q e) ∧
    ∀ e ∈ es, ∀ f ∈ es, e.source = f.source → e.owner = f.owner

def Recognizes : Prop :=
  ∀ q es, check q es = true ↔ Legal q es

/-- Same-source, same-owner duplicates are harmless in the atomic plan. -/
def OrderIndependent : Prop :=
  ∀ q es fs, check q es = true → es.toFinset = fs.toFinset →
    check q fs = true ∧ applyAll q es = applyAll q fs

def NetEffect : Prop :=
  ∀ q es, check q es = true →
    let t := applyAll q es
    SlotPlan slots q t es.toFinset ∧
    violations t = violations q \ keys es ∧
    (violations t).card + (keys es).card = (violations q).card ∧
    (violations t).card < (violations q).card

/-- Requires each normalized edit to pass the actual frozen gate in order.
    A prefix need not terminate the entire query. -/
def serial (q : Query) (es : List Edit) : List (Event Query Key Edit Bool) :=
  let start := init q (violations q)
  let step := fun (c : Cursor Query Key) (e : Edit) =>
    advance environment c (.candidate (applyEdit c.state.q e) false)
  (es.foldl (fun (acc : Cursor Query Key × List (Event Query Key Edit Bool)) e =>
    let (ev, d) := step acc.1 e
    (d, acc.2 ++ [ev])) (start, [])).2

def Serializable : Prop :=
  ∀ q es, check q es = true →
    let log := serial q es.eraseDups
    let t := applyAll q es
    Execution environment 1 (init q (violations q)) log ⟨⟨t, violations t, keys es⟩, 0⟩ ∧
    countAccept log = es.eraseDups.length ∧ countAccept log = (keys es).card

/-- Conversely, an accepted prefix factors through one simultaneous plan.
    The history uses keys from the original query, not the final state. -/
def Factorization : Prop :=
  ∀ k q log c, Execution environment k (init q (violations q)) log c →
    0 < countAccept log →
    ∃ es, check q es = true ∧ es.Nodup ∧ es.length = countAccept log ∧
      applyAll q es = c.state.q ∧ keys es = c.state.H

def accepts (q t : Query) (es : List Edit) : Bool :=
  check q es && decide (applyAll q es = t)

def ExactChecker : Prop :=
  ∀ q t es, accepts q t es = true ↔
    Legal q es ∧ SlotPlan slots q t es.toFinset

def q0 : Query := ⟨⟨some .floor, "name"⟩, ⟨none,"id"⟩, ⟨none,"id"⟩, 1⟩
def a : Edit := ⟨q0.first,.building⟩
def b : Edit := ⟨q0.second,.floor⟩
def conflict : Edit := ⟨q0.second,.building⟩
def good : Query := ⟨⟨some .building,"name"⟩, ⟨some .floor,"id"⟩, ⟨some .floor,"id"⟩, 1⟩

def Examples : Prop :=
  accepts q0 good [a,b,a] = true ∧ accepts q0 good [b,a] = true ∧
  check q0 [b,conflict] = false ∧ check q0 [] = false ∧
  accepts q0 {good with threshold := 2} [a,b] = false ∧
  accepts q0 {good with filterCol := target conflict} [a,b] = false

def Targets : Prop :=
  Recognizes ∧ OrderIndependent ∧ NetEffect ∧ Serializable ∧
  Factorization ∧ ExactChecker ∧ Examples

end PostSQLFix.Contracts.Batch
