import Suite.Search
set_option autoImplicit false
namespace Suite
open PostSQLFix.Transport

/-- Rebase the final form on the original state. Intermediate drafts carry
    no authority and consume no monitor actions in this counterfactual test. -/
def finish (start : Tree) : List Tree → Tree
  | [] => start
  | x::xs => finish x xs
def footprint (start : Tree) : List Tree → List Addr
  | [] => []
  | x::xs => slots (diff start x) ++ footprint x xs
def net (start : Tree) (xs : List Tree) :=
  delta (image start) (image (finish start xs)) (footprint start xs)

def merged (E : Environment) (s : Session) (xs : List Tree) (r : Option ProofOfRun) :=
  ready E s (finish s.current xs) .extracted r

def replayable (E : Environment) (s : Session) (xs : List Tree)
    (r : Option ProofOfRun) (bs : Bundle) : Prop :=
  FromSource E s (finish s.current xs) .extracted r bs ∧
  (writesOf bs).Perm (net s.current xs)

structure SpliceTargets : Prop where
  append : ∀ a xs ys, finish a (xs ++ ys) = finish (finish a xs) ys
  domain : ∀ a xs ys, footprint a (xs ++ ys) =
    footprint a xs ++ footprint (finish a xs) ys
  covered : ∀ a xs p, image a p ≠ image (finish a xs) p → p ∈ footprint a xs
  exact : ∀ a xs, patch (image a) (net a xs) = some (image (finish a xs))
  minimal : ∀ a xs, (net a xs).Perm (diff a (finish a xs))
  invariant : ∀ a xs ys, finish a xs = finish a ys → (net a xs).Perm (net a ys)
  dedup : ∀ a xs, (slots (net a xs)).Nodup
  cyclic : ∀ a xs, net a xs = [] ↔ finish a xs = a
  associative : ∀ a xs ys, (net a (xs ++ ys)).Perm
    (squash (image a) (net a xs) (net (finish a xs) ys))
  exactSearch : ∀ E s xs r, (merged E s xs r).isSome ↔ ∃ bs, replayable E s xs r bs
  sameFinal : ∀ E s xs ys r, finish s.current xs = finish s.current ys →
    merged E s xs r = merged E s ys r
  cannotMint : ∀ E s xs r p, p ∈ slots (net s.current xs) →
    (∀ op ∈ menuOf E s, p ∉ slots op.writes) → merged E s xs r = none
  noProgress : ∀ E s xs r, finish s.current xs = s.current → merged E s xs r = none
  noUnlockedHistory : ∀ E s xs r u, merged E s xs r = some u →
    Disjoint (active u.ledger) s.ledger.history ∧ s.ledger.history ⊆ u.ledger.history
  oneTransition : ∀ E s xs r u, merged E s xs r = some u →
    u.current = finish s.current xs ∧
    u.ledger.history = s.ledger.history ∪ (active s.ledger \ active u.ledger)
  finalReceipt : ∀ E s xs r u, merged E s xs r = some u →
    active u.ledger = ∅ → ∃ a, r = some a ∧ a.sql = finish s.current xs ∧
      a.origin = s.initial ∧ usable E s.initial u.current a = true

end Suite
