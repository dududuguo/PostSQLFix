import FrontierLab.Dominance
set_option autoImplicit false
namespace FrontierLab.Cache
open Suite PostSQLFix.Transport Recovery

open Dominance

/- Reference cache for *structural* negative results. Exact offer and
   receipt, fixed environment. Do not transfer a timeout between epochs.
   A less restrictive rejected state can cover a stricter query. -/
structure Fact where
  src : Session
  offer : Offer
  receipt : Option ProofOfRun

def Bad (E : Environment) (p : Fact) := accept E p.src p.offer p.receipt = none
def Covers (p q : Fact) :=
  p.offer = q.offer ∧ p.receipt = q.receipt ∧ Sim p.src q.src

def Hit (cs : List Fact) (q : Fact) := ∃ p ∈ cs, Covers p q
def Trust (E : Environment) (cs : List Fact) := ∀ p ∈ cs, Bad E p
def Reduced (cs : List Fact) := cs.Pairwise (fun p q => ¬ Covers p q ∧ ¬ Covers q p)

/- A logical specification. The finite representation of ledger.names
   needs a verified equality implementation before production use. -/
open Classical in
noncomputable def insertFact (cs : List Fact) (p : Fact) :=
  if Hit cs p then cs else p :: cs.filter (fun q => decide (¬ Covers p q))

noncomputable def normalize (cs : List Fact) := cs.foldl insertFact []

structure Goals : Prop where
  refl : ∀ p, Covers p p
  trans : ∀ p q r, Covers p q → Covers q r → Covers p r
  anti : ∀ p q, Covers p q → Covers q p → p = q
  reject : ∀ E p q, Bad E p → Covers p q → Bad E q
  negative : ∀ E cs q, Trust E cs → Hit cs q → Bad E q
  noWinnerLost : ∀ E cs (q : Fact) t, Trust E cs →
    accept E q.src q.offer q.receipt = some t → ¬ Hit cs q
  exactly : ∀ cs p q, Hit (insertFact cs p) q ↔ Hit cs q ∨ Covers p q
  subset : ∀ cs p, insertFact cs p ⊆ p::cs
  reduced : ∀ cs p, Reduced cs → Reduced (insertFact cs p)
  descent : ∀ cs p, ¬ Hit cs p → (∃ q ∈ cs, Covers p q) →
    (insertFact cs p).length ≤ cs.length
  fold : ∀ cs (xs : List Fact) q, Hit (xs.foldl insertFact cs) q ↔ Hit cs q ∨ Hit xs q
  normalizeExact : ∀ cs q, Hit (normalize cs) q ↔ Hit cs q
  normalizeTrusted : ∀ E cs, Trust E cs → Trust E (normalize cs)
  normalizeReduced : ∀ cs, Reduced (normalize cs)
  minimum : ∀ cs p, p ∈ normalize cs ↔
    p ∈ cs ∧ ∀ q ∈ cs, Covers q p → p = q
  permutation : ∀ cs ds, List.Perm cs ds → List.Perm (normalize cs) (normalize ds)
  idempotent : ∀ cs, List.Perm (normalize (normalize cs)) (normalize cs)
  merge : ∀ cs ds, List.Perm (normalize (normalize cs ++ normalize ds)) (normalize (cs ++ ds))
end FrontierLab.Cache
