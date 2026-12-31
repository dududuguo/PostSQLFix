import FrontierLab.Audit
set_option autoImplicit false
namespace FrontierLab.Oracle
open Suite PostSQLFix.Transport Recovery

open DFS Replay

/- Reference search for a single stored parent. Enumerate all *accepted*
   continuations up to the depth bound. This ignores total costs, caching
   and early stopping. It measures menu reachability, never answer EX. -/
def choices (g : Config) (s : Session) :=
  ((g.options s).take g.width).filter fun t => g.keys.state s.current != g.keys.state t.a.offer.sql

def leaves (g : Config) (s : Session) : Nat → List Session
  | 0 => []
  | n+1 => (choices g s).flatMap fun t =>
    match outcome g s t with
    | none => []
    | some u => if active u.ledger = ∅ then [u] else leaves g u n

inductive Can (g : Config) : Session → Nat → Session → Prop
  | terminal {s t u} : t ∈ choices g s → outcome g s t = some u →
      active u.ledger = ∅ → Can g s 1 u
  | via {s t u n v} : t ∈ choices g s → outcome g s t = some u →
      active u.ledger ≠ ∅ → Can g u n v → Can g s (n+1) v

def allLeaves (g : Config) (c : Checkpoint) :=
  (frames g c.parents).flatMap fun p => leaves g p.src (g.depth-p.level)

def MenuSub (g h : Config) :=
  g.env = h.env ∧ ∀ s, choices g s ⊆ choices h s

structure Goals : Prop where
  exact : ∀ g s n u, u ∈ leaves g s n ↔ ∃ d, d ≤ n ∧ Can g s d u
  positive : ∀ g s n u, Can g s n u → 0 < n ∧ n ≤ (active s.ledger).card
  path : ∀ g s n u, Can g s n u → Model.DepthPath g.env s n u
  witness : ∀ g s n u, Can g s n u →
    ∃ xs : List Attempt, xs.length = n ∧ Dominance.follow g.env s xs = some u
  receipt : ∀ g s n u, Can g s n u → Model.CleanReceipt g.env s u
  monotone : ∀ g s m n, m ≤ n → leaves g s m ⊆ leaves g s n
  saturation : ∀ g (s : Session) n, (active s.ledger).card ≤ n → ∀ u,
    u ∈ leaves g s n ↔ u ∈ leaves g s (active s.ledger).card
  grow : ∀ g h, MenuSub g h → ∀ s n, leaves g s n ⊆ leaves h s n
  orderInvariant : ∀ (g h : Config), g.env = h.env → (∀ s, (choices g s).Perm (choices h s)) →
    ∀ s n, (leaves g s n).Perm (leaves h s n)
  parent : ∀ g c u, u ∈ allLeaves g c ↔
    ∃ p ∈ frames g c.parents, ∃ d, p.level+d ≤ g.depth ∧ Can g p.src d u
  forecast : ∀ g c n u, (iterate g (start g c) n).winner = some u → u ∈ allLeaves g c
  impossible : ∀ g c, allLeaves g c = [] → (finish g (start g c)).winner = none
  singleton : ∀ g c q, (∀ u ∈ allLeaves g c, u.current = q) →
    ∀ t, (finish g (start g c)).winner = some t → t.current = q
  frontier : ∀ g c n, ∀ p ∈ (iterate g (start g c) n).todo,
    p.level ≤ g.depth → leaves g p.src (g.depth-p.level) ⊆ allLeaves g c
  noBudgetChange : ∀ g c l, allLeaves {g with lim := l} c = allLeaves g c
end FrontierLab.Oracle
