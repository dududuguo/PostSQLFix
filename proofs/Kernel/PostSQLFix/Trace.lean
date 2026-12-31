import PostSQLFix.Kernel

/-! Declarative traces, refinement and K1 proof targets. -/
set_option autoImplicit false
namespace PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)
variable [DecidableEq Key] [DecidableEq Op]

/-- Declarative execution permits conservative rejection. No call to gate here. -/
inductive Step (K : Nat) : Cursor Q Key → Event Q Key Op Hint → Cursor Q Key → Prop
  | reject (c : Cursor Q Key) (r : Reply Q Hint) (why : Reason)
      (enabled : Enabled K c) :
      Step K c ⟨r, .reject why⟩ ⟨c.state, c.j + 1⟩
  | accept (c : Cursor Q Key) (t : Q) (h : Hint) (w : Finset Key) (L : Finset Op)
      (enabled : Enabled K c) (analyzed : E.analyze t = some w)
      (progress : w.card < c.state.V.card) (history : Disjoint w c.state.H)
      (nonempty : L.Nonempty) (authorized : L ⊆ E.candidateOps c.state.q)
      (localOk : S.planRel c.state.q t L) :
      Step K c ⟨.candidate t h, .accept L ⟨t, w, c.state.H ∪ (c.state.V \ w)⟩⟩
        ⟨⟨t, w, c.state.H ∪ (c.state.V \ w)⟩, 0⟩

inductive Trace (K : Nat) :
    Cursor Q Key → List (Event Q Key Op Hint) → Cursor Q Key → Prop
  | nil (c : Cursor Q Key) : Trace K c [] c
  | cons {c d f : Cursor Q Key} {e : Event Q Key Op Hint} {es : List (Event Q Key Op Hint)}
      (first : Step E S K c e d) (rest : Trace K d es f) : Trace K c (e :: es) f

/-- Proof targets. Use e.g. theorem my_control : K1a E S := ... in a separate module. -/
def AdvanceRefines : Prop :=
  P2 E S → ∀ K c r e d, WF E c.state → Enabled K c →
    advance E c r = (e,d) → e.reply = r ∧ Step E S K c e d

def StepPreserves : Prop :=
  ∀ K c e d, WF E c.state → Step E S K c e d →
    WF E d.state ∧ d.j ≤ K ∧ c.state.H ⊆ d.state.H

def StepDecreases : Prop :=
  ∀ K c e d, Step E S K c e d → fuel K d + 1 ≤ fuel K c

def TraceBound : Prop :=
  ∀ K c es d, Trace E S K c es d →
    es.length + fuel K d ≤ fuel K c ∧
    countAccept es + d.state.V.card ≤ c.state.V.card

def K1a : Prop :=
  ∀ K q v P, P2 E S → E.analyze q = some v →
    ∃ z, run E K q P = some z ∧
      Trace E S K (init q v) z.log z.last ∧ Follow P (init q v) z.log ∧
      Terminal K z.last z.tag ∧ WF E z.last.state ∧
      z.log.length + fuel K z.last ≤ K * v.card ∧
      countAccept z.log + z.last.state.V.card ≤ v.card

def K1b : Prop :=
  ∀ K q v P z, P2 E S → A1 E S → E.analyze q = some v →
    run E K q P = some z → z.tag = .clean →
    ∀ o, S.obligation z.last.state.q o → S.holds z.last.state.q o

def K1c : Prop :=
  ∀ (K : Nat) (q : Q) (v : Finset Key) (P : Proposer Q Key Op Hint) t h L,
    0 < K → E.analyze q = some v → v.Nonempty →
    P (init q v) [] = .candidate t h → E.analyze t = some ∅ →
    L ∈ E.enumerate q t h → Pass E q t L →
    ∃ z, run E K q P = some z ∧ z.log.length = 1 ∧
      z.tag = .clean ∧ z.last = ⟨⟨t, ∅, v⟩, 0⟩

end PostSQLFix
