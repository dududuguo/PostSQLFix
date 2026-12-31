import FrontierLab.Publish
set_option autoImplicit false
namespace FrontierLab.TraceCheck
open Suite PostSQLFix.Transport Recovery

open DFS Replay

/- Protocol for external billing audits. A claim has only a state key and
   its proposed one-based attempt number. Reconstruct counters; never trust
   the final counter values reported by the logger. -/
abbrev Claim := Nat × Nat
def one (l : Limits) (b : Bills) (e : Claim) : Option Bills := do
  let c ← debit l b e.1
  guard (c.used e.1 == e.2)
  return c

def inspect (l : Limits) (b : Bills) (xs : List Claim) := xs.foldlM (one l) b
def sources (xs : List Claim) := xs.map Prod.fst
def ordered (b : Bills) (xs : List Claim) :=
  ∀ pre e post, xs = pre ++ e::post →
    e.2 = b.used e.1 + (sources pre).count e.1 + 1
def claims (g : Config) (m : Machine) :=
  m.log.reverse.map fun e => (Audit.source g e,e.number)

def tag (b : Bills) : List Nat → List Claim
  | [] => []
  | k::ks => (k,b.used k+1) :: tag {b with used := fun j => if j = k then (b.used j + 1) else b.used j} ks

structure Goals : Prop where
  oneExact : ∀ l b e c, one l b e = some c ↔ debit l b e.1 = some c ∧ e.2 = b.used e.1+1
  split : ∀ l b xs ys, inspect l b (xs ++ ys) = (inspect l b xs).bind (fun c => inspect l c ys)
  strip : ∀ b ks, sources (tag b ks) = ks
  canonical : ∀ b xs, ordered b xs ↔ xs = tag b (sources xs)
  numberingUnique : ∀ b xs ys, ordered b xs → ordered b ys → sources xs = sources ys → xs = ys
  projection : ∀ l b xs c, inspect l b xs = some c ↔
    Meter.pay l b (sources xs) = some c ∧ ordered b xs
  complete : ∀ l b ks, inspect l b (tag b ks) = Meter.pay l b ks
  failureSite : ∀ l b xs, inspect l b xs = none →
    ∃ pre e post c, xs = pre ++ e::post ∧ inspect l b pre = some c ∧
      (debit l c e.1 = none ∨ e.2 ≠ c.used e.1+1)
  tampering : ∀ l b xs ys c, inspect l b xs = some c → sources xs = sources ys →
    xs ≠ ys → inspect l b ys = none
  reset : ∀ l b xs ys c (e : Claim), inspect l b xs = some c →
    e.1 ∈ sources xs → e.2 = 1 → inspect l b (xs ++ e::ys) = none
  certified : ∀ g cp n,
    let m := iterate g (start g cp) n
    inspect g.lim (Meter.bills cp.charges []) (claims g m) = some m.core.bill
  full : ∀ j m, Publish.execute j = some m →
    inspect (Publish.cfg j).lim (Meter.bills (Replay.counts j.keys j.events) [])
      (claims (Publish.cfg j) m) = some m.core.bill
  unavoidable : ∀ l xs ys, Meter.Fits l xs [] →
    ((∃ cs, sources cs = ys ∧ (inspect l (Meter.bills xs []) cs).isSome) ↔ Meter.Fits l xs ys)
  sameTotalsWrongOrder : ∃ l b xs ys, List.Perm xs ys ∧ (inspect l b xs).isSome ∧
    inspect l b ys = none
end FrontierLab.TraceCheck
