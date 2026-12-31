import PostSQLFix.Runtime1
import PostSQLFix.Runtime2
import PostSQLFix.Replay

/-! Acceptance criteria for a concrete SQL fragment. All targets are propositions. -/
set_option autoImplicit false
namespace PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)
variable [DecidableEq Key] [DecidableEq Op]
variable [DecidableEq Q] [DecidableEq Hint]
variable {Fault : Type} (D : FaultDomain Q Key Fault)
variable {Pos Val : Type} (B : Slots Q Op Pos Val)

/-- Optional stronger target for the paper's existential plan search.
    A hint can rank plans but must not suppress all valid witnesses. -/
def SearchComplete : Prop :=
  ∀ q t h, (∃ L : Finset Op, L.Nonempty ∧ L ⊆ E.candidateOps q ∧ S.planRel q t L) →
    ∃ M ∈ E.enumerate q t h, Pass E q t M

def GateExact : Prop :=
  P2 E S → SearchComplete E S →
  ∀ (s : State Q Key) t h, WF E s →
    ((∃ L next, gate E s (.candidate t h) = .accept L next) ↔
      ∃ w, E.analyze t = some w ∧ w.card < s.V.card ∧ Disjoint w s.H ∧
        ∃ L : Finset Op, L.Nonempty ∧ L ⊆ E.candidateOps s.q ∧ S.planRel s.q t L)

/-- A concrete rule instance must supply both a successful repair and a
    clean but unauthorized variant. This is stronger than conditional K1c. -/
def WitnessPair (q t bad : Q) (h : Hint) (p : Pos) : Prop :=
  ∃ v L, E.analyze q = some v ∧ v.Nonempty ∧
    (∃ o, S.obligation q o ∧ ¬ S.holds q o) ∧
    E.analyze t = some ∅ ∧ E.analyze bad = some ∅ ∧
    L ∈ E.enumerate q t h ∧ Pass E q t L ∧
    ¬ Written B q L p ∧ B.read bad p ≠ B.read q p ∧
    (∀ i, i ≠ p → B.read bad i = B.read t i) ∧
    L ∈ E.enumerate q bad h ∧ E.planCheck q bad L = false ∧
    (∀ M : Finset Op, M.Nonempty → M ⊆ E.candidateOps q → ¬ Written B q M p) ∧
    (∃ z, run E 1 q (fun _ _ => .candidate t h) = some z ∧
      z.tag = .clean ∧ z.last.state.q = t ∧ z.log.length = 1) ∧
    (∃ z, run E 1 q (fun _ _ => .candidate bad h) = some z ∧
      z.tag = .exhausted ∧ z.last.state = (init q v).state ∧ z.log.length = 1)

/-- Actual obligations for a concrete fixed-shape fragment. Keep E, S, B
    fixed externally. Never use an existential choice of a convenient spec. -/
def FragmentTargets : Prop :=
  A1 E S ∧ P2 E S ∧
  AcceptedDecrease E ∧ Runtime1 E S ∧ Runtime1Frame E S B ∧ Runtime2 E ∧
  (∀ q t L, S.planRel q t L → SlotPlan B q t L) ∧
  (∀ q t, (∀ p, B.read q p = B.read t p) → q = t) ∧
  (∃ q t bad h p, WitnessPair E S B q t bad h p) ∧
  K1a E S ∧ K1b E S ∧ K1c E ∧ K2a E ∧ K2b E ∧ ExactReplay E ∧
  T1 E S ∧ T2 E S ∧ T3 E S ∧ T4 E S B

/-- Only for an instance claiming exhaustive plan recognition and semantic
    fault tracking. The domain and its interpretation must be fixed first. -/
def PaperTargets : Prop :=
  FragmentTargets E S B ∧ SearchComplete E S ∧ GateExact E S ∧
  IdentityAdequate E D ∧ EntityInterval E S D

end PostSQLFix
