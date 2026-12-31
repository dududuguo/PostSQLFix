import Fidelity.Archive
import Fidelity.Keys
set_option autoImplicit false
namespace Fidelity.Wire
open Suite PostSQLFix.Transport FrontierLab Recovery
open Archive
structure Row where
  src : Keys.SQL
  dst : Option Keys.SQL
  digest : Option String
  number : Nat
  state : Nat
  grant : Option Attempt
def project (x : Row) : Replay.Event :=
  ⟨x.state,x.number,x.src.tree,x.dst.map Keys.SQL.tree,x.grant⟩
def pack (x : Row) : Record := ⟨x.src.text,x.digest,project x⟩
def corpus (xs : List Row) := xs.flatMap fun x => x.src :: x.dst.toList
def consistent (start : Keys.SQL) : List Row → Bool
  | [] => true
  | x::xs => x.src == start &&
    match x.grant with
    | none => consistent start xs
    | some a => match x.dst with
      | none => false
      | some t => a.offer.source == start.tree && a.offer.sql == t.tree && consistent t xs
def tip (s : Keys.SQL) (xs : List Row) :=
  xs.foldl (fun q x => if x.grant.isSome then x.dst.getD q else q) s
def charges (c : Keys.Codec) (xs : List Row) := xs.map fun x => c.state x.src.lex
def edges (c : Keys.Codec) (xs : List Row) :=
  xs.filterMap fun x => x.dst.map (Keys.edge c x.src)
def checked (f : String → String) (s : Keys.SQL) (j : Publish.Job) (xs : List Row) := do
  guard (s.tree == j.root.current && consistent s xs)
  load f true j (xs.map pack)
structure Goals : Prop where
  split : ∀ s xs ys, consistent s (xs ++ ys) = (consistent s xs && consistent (tip s xs) ys)
  tipCat : ∀ s xs ys, tip s (xs ++ ys) = tip (tip s xs) ys
  splice : ∀ s xs x ys, consistent s (xs ++ x::ys) → x.src = tip s xs
  grant : ∀ s xs, consistent s xs → ∀ x ∈ xs, ∀ a, x.grant = some a →
    a.offer.source = x.src.tree ∧ ∃ t, x.dst = some t ∧ a.offer.sql = t.tree
  billed : ∀ c xs k, Keys.Agree c k (corpus xs) →
    Replay.counts k (xs.map project) = charges c xs
  labels : ∀ c xs k, Keys.Agree c k (corpus xs) →
    Replay.edges k (xs.map project) = edges c xs
  rawTip : ∀ E k n cp xs d s, consistent s xs → s.tree = cp.tip.current →
    Replay.replay E k n cp (xs.map project) = some d → d.tip.current = (tip s xs).tree
  legacy : ∀ f s j xs cp, checked f s j xs = some cp →
    load f false j (xs.map pack) = some cp
  authenticity : ∀ f s j xs cp, checked f s j xs = some cp →
    ∀ pre x post, xs = pre ++ x::post → x.digest = some (f (tip s pre).text)
  replay : ∀ f s j xs cp, checked f s j xs = some cp →
    Publish.readJob {j with events := xs.map project} = some cp
  finalTree : ∀ f s j xs cp, checked f s j xs = some cp → cp.tip.current = (tip s xs).tree
  exactLedger : ∀ f s j xs cp c, checked f s j xs = some cp →
    Keys.Agree c j.keys (corpus xs) → cp.charges = charges c xs ∧ cp.seen = edges c xs
  stateBudget : ∀ f s j xs cp c, checked f s j xs = some cp →
    Keys.Faithful c → Keys.Agree c j.keys (corpus xs) →
    ∀ l, (xs.map (fun x => x.src.lex)).count l ≤ j.policy.perState
  historyDepth : ∀ f s j xs cp, checked f s j xs = some cp →
    cp.parents.length ≤ j.policy.depth ∧ cp.parents.length ≤ (active j.root.ledger).card
  sourceSwap : ∀ s xs x ys u, consistent s (xs ++ x::ys) → u.text ≠ x.src.text →
    consistent s (xs ++ {x with src := u}::ys) = false
  aliasGap : ∃ s x, x.src.tree = s.tree ∧ x.src.lex ≠ s.lex ∧
    verifySources id true [pack x] ∧ consistent s [x] = false
end Fidelity.Wire
