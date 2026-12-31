import Continuity
set_option autoImplicit false

namespace P0.Text
open Spec

/-- Independent parser and printer. No round-trip law, injectivity, truthful
    cache, or successful execution is assumed. Control fields never replace
    the exact text sent to the observer. -/
structure Call where
  request : Request
  original : String
  sql : String
  deriving Repr, DecidableEq
structure Reply where
  echo : Call
  status : Result
  deriving Repr, DecidableEq
structure Driver where
  db : Catalog
  session : Nat
  executor : Nat
  snapshot : Option Nat
  original : String
  parse : String → Option Query
  printSQL : Query → String
  observe : Call → Option Reply
  k : Nat
  limit : Nat

def root (d : Driver) := (d.parse d.original).getD []
def textFor (d : Driver) (q : Query) := if q = root d then d.original else d.printSQL q
def call (d : Driver) (r : Request) : Call :=
  ⟨r,d.original,textFor d r.point.tip⟩
def observe (d : Driver) (r : Request) : Option Receipt := do
  let x := call d r
  if d.parse x.original != some r.origin || d.parse x.sql != some r.point.tip then none
  else
    let y ← d.observe x
    if y.echo == x then some ⟨r,y.status⟩ else none
def context (d : Driver) : Context :=
  ⟨d.db,d.session,d.executor,d.snapshot,root d,d.k,d.limit,observe d⟩
def output (d : Driver) (xs : List Offer) :=
  textFor d (publish (context d) xs)

/-- Independently inspect a charged step and both raw external observations.
    No reference to publish, deliver, fetch, cached ticket, or Eligible. -/
def EvidenceOfRun (d : Driver) (xs : List Offer) (sql : String) :=
  let c := context d
  let p := (run c xs).point
  let first : Cursor := ⟨c.origin,[],0,0,0⟩
  let old : Call := ⟨⟨d.session,d.executor,d.snapshot,c.origin,first⟩,d.original,d.original⟩
  let finalCall : Call := ⟨⟨d.session,d.executor,d.snapshot,c.origin,p⟩,d.original,sql⟩
  d.parse d.original = some c.origin ∧ d.parse sql = some p.tip ∧
  d.observe old = some ⟨old,.sql⟩ ∧
  ∃ pre a rest z, xs = pre ++ a :: rest ∧
    a.target = p.tip ∧ a.source = request c (run c pre).point ∧
    p.spent = (run c pre).point.spent + 1 ∧ FrameOK d.db (tip c pre) p.tip ∧
    Faithful d.db (tip c pre) p.tip a.proof ∧ Clean d.db p.tip ∧ Supported d.db p.tip ∧
    (z = Result.rows ∨ z = Result.empty) ∧ d.observe finalCall = some ⟨finalCall,z⟩

structure Targets : Prop where
  publication : ∀ d xs, output d xs ≠ d.original → EvidenceOfRun d xs (output d xs)
  outputIff : ∀ d xs, output d xs ≠ d.original ↔ 0 < (run (context d) xs).point.commits ∧
    Clean d.db (tip (context d) xs)
  exactBytes : ∀ d xs, output d xs ≠ d.original →
    output d xs = d.printSQL (tip (context d) xs) ∧
    d.parse (output d xs) = some (tip (context d) xs)
  mismatch : ∀ d xs, d.parse (d.printSQL (tip (context d) xs)) ≠ some (tip (context d) xs) →
    output d xs = d.original
  unknownOriginal : ∀ d xs, d.parse d.original = none → run (context d) xs = start (context d)
  collision : ∀ d xs ys, output d xs ≠ d.original → output d xs = output d ys →
    tip (context d) xs = tip (context d) ys
  noInventedReceipt : ∀ d xs,
    (∀ x z, d.observe x = some ⟨x,z⟩ → z ≠ .rows ∧ z ≠ .empty) → output d xs = d.original
  echo : ∀ d r y, d.observe (call d r) = some y → y.echo ≠ call d r →
    observe d r = none
  parserFailAtomic : ∀ d xs a, Clean d.db a.target →
    d.parse (textFor d a.target) ≠ some a.target →
    let c := context d
    tip c (xs ++ [a]) = tip c xs ∧
    (run c (xs ++ [a])).point.history = (run c xs).point.history ∧
    (run c (xs ++ [a])).ticket = (run c xs).ticket
end P0.Text
