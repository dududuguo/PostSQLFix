import Machine
set_option autoImplicit false
namespace P0
open Eval Spec

namespace Spec
def Seen (c : Context) (xs : List Offer) (f : Fault) :=
  ∃ front rest, xs = front ++ rest ∧ Present c.db (tip c front) f
end Spec

/-- All traces start at the real initializer. No assumed reachability,
    pre-linked steps, well-formed histories or pre-certified candidates. -/
structure ContinuityTargets : Prop where
  history : ∀ c xs f, f ∈ (run c xs).point.history ↔
    Seen c xs f ∧ ¬Present c.db (tip c xs) f
  distinct : ∀ c xs, (run c xs).point.history.Nodup
  monotone : ∀ c xs ys, (run c xs).point.history.IsPrefix (run c (xs ++ ys)).point.history
  interval : ∀ c xs ys zs f, Present c.db (tip c xs) f →
    Present c.db (tip c (xs ++ ys ++ zs)) f → Present c.db (tip c (xs ++ ys)) f
  anyScope : ∀ c xs ys zs x z, SameFault c.db (tip c xs) x (tip c (xs ++ ys ++ zs)) z →
    ∃ y, SameFault c.db (tip c xs) x (tip c (xs ++ ys)) y ∧
      SameFault c.db (tip c (xs ++ ys)) y (tip c (xs ++ ys ++ zs)) z
  thirdName : ∀ c xs ys zs a x y f, At c.db (tip c xs) x f →
    ¬Present c.db (tip c (xs ++ ys)) f → SameFault c.db (tip c xs) x a.target y →
    attempt c (run c (xs ++ ys ++ zs)) a = none
  neverTwice : ∀ c xs ys, tip c xs = tip c (xs ++ ys) →
    (run c xs).point.commits = (run c (xs ++ ys)).point.commits
  supportedTip : ∀ c xs, 0 < (run c xs).point.commits → Supported c.db (tip c xs)
  strict : ∀ c xs ys, (run c xs).point.commits < (run c (xs ++ ys)).point.commits →
    Fewer c.db (tip c xs) (tip c (xs ++ ys))
  conservation : ∀ c xs, (run c xs).point.commits + (active c.db (tip c xs)).length ≤
    (active c.db c.origin).length
  charge : ∀ c xs a, (run c (xs ++ [a])).point.spent =
    (run c xs).point.spent + if enabled c (run c xs) then 1 else 0
  retry : ∀ c xs a, enabled c (run c xs) = true → attempt c (run c xs) a = none →
    (run c (xs ++ [a])).point.retries = (run c xs).point.retries + 1
  account : ∀ c xs, let p := (run c xs).point
    p.retries ≤ c.k ∧ p.spent ≤ c.limit ∧ p.spent ≤ xs.length ∧
    p.spent ≤ c.k * p.commits + p.retries ∧ p.commits + p.retries ≤ p.spent
  bound : ∀ c xs, (run c xs).point.spent ≤ c.k * (active c.db c.origin).length
  exhausted : ∀ c xs ys, let p := (run c xs).point
    (p.retries ≥ c.k ∨ p.spent ≥ c.limit) → run c (xs ++ ys) = run c xs
  stopped : ∀ c xs ys, Clean c.db (tip c xs) → run c (xs ++ ys) = run c xs
  paidRejection : ∀ c xs ys, (∀ a ∈ ys, ∀ s, attempt c s a = none) →
    tip c (xs ++ ys) = tip c xs ∧
    (run c (xs ++ ys)).point.history = (run c xs).point.history

/-- The caller can return a stale cache record. Even a well-formed record
    must agree with the installed ticket. Output is the actual query object. -/
def deliver (c : Context) (s : State) (cache : Option Receipt) : Query :=
  match cache with
  | none => c.origin
  | some r =>
    if s.ticket == some r && r.request == request c s.point && success r.result &&
        supported c.db s.point.tip && (active c.db s.point.tip).isEmpty
    then s.point.tip else c.origin
def publish (c : Context) (xs : List Offer) :=
  let s := run c xs
  deliver c s s.ticket

namespace Spec
/-- The successful observation belongs to a specific charged offer in this
    trace, with exact source, query, ledger, executor and session. -/
def Issued (c : Context) (xs : List Offer) (r : Receipt) :=
  ∃ front a rest, xs = front ++ a :: rest ∧
    let prior := run c front
    let p := (run c xs).point
    a.source = request c prior.point ∧ a.target = p.tip ∧
    p.spent = prior.point.spent + 1 ∧ p.commits = prior.point.commits + 1 ∧
    HUpdate c.db prior.point p ∧ Faithful c.db prior.point.tip p.tip a.proof ∧
    FrameOK c.db prior.point.tip p.tip ∧ Fewer c.db prior.point.tip p.tip ∧
    r.request = request c p ∧ c.observe r.request = some r ∧
    (r.result = .rows ∨ r.result = .empty)
end Spec

structure PublicationTargets : Prop where
  entry : ∀ c xs, ¬Observed c (start c).point .sql → run c xs = start c
  original : ∀ c xs, Executed c (start c).point → publish c xs = c.origin
  provenance : ∀ c xs r, (run c xs).ticket = some r → Issued c xs r
  full : ∀ c xs cache, deliver c (run c xs) cache ≠ c.origin →
    ∃ r, cache = some r ∧ Issued c xs r ∧ Observed c (start c).point .sql ∧
      deliver c (run c xs) cache = r.request.point.tip ∧
      Clean c.db r.request.point.tip ∧ Supported c.db r.request.point.tip ∧
      (∀ f, ¬Present c.db r.request.point.tip f)
  exact : ∀ c xs, publish c xs ≠ c.origin ↔
    (0 < (run c xs).point.commits ∧ Clean c.db (tip c xs))
  converse : ∀ c xs a, Allowed c (run c xs) a → Clean c.db a.target →
    publish c (xs ++ [a]) = a.target ∧ publish c (xs ++ [a]) ≠ c.origin
  noPartial : ∀ c xs f cache, Present c.db (tip c xs) f →
    deliver c (run c xs) cache = c.origin
  noReceipt : ∀ c xs cache, (run c xs).ticket = none → deliver c (run c xs) cache = c.origin
  noSwap : ∀ c xs r, r.request.point.tip ≠ tip c xs →
    deliver c (run c xs) (some r) = c.origin
  noReplay : ∀ c xs r, r.request ≠ request c (run c xs).point →
    deliver c (run c xs) (some r) = c.origin
  authentic : ∀ c xs r, c.observe r.request ≠ some r →
    deliver c (run c xs) (some r) = c.origin
  resultBound : ∀ c xs r z, (run c xs).ticket = some r → z ≠ r.result →
    deliver c (run c xs) (some {r with result := z}) = c.origin
  atomic : ∀ c xs a, Clean c.db a.target →
    ¬Executed c (candidate c (run c xs).point a.target) →
    tip c (xs ++ [a]) = tip c xs ∧
    (run c (xs ++ [a])).point.history = (run c xs).point.history ∧
    (run c (xs ++ [a])).ticket = (run c xs).ticket
  unique : ∀ c xs r z, Issued c xs r → Issued c xs z → r = z
  final : ∀ c xs ys, publish c xs ≠ c.origin → run c (xs ++ ys) = run c xs
  fallback : ∀ c xs, publish c xs = c.origin ∨
    (publish c xs = tip c xs ∧ Executed c (run c xs).point ∧ Clean c.db (publish c xs))

end P0
