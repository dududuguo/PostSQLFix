import Mathlib.Data.Finset.Card

/-! States, replies, the executable environment and the independent specification. -/
set_option autoImplicit false
namespace PostSQLFix

structure State (Q Key : Type) where
  q : Q
  V : Finset Key
  H : Finset Key
  deriving DecidableEq

structure Cursor (Q Key : Type) where
  state : State Q Key
  j : Nat
  deriving DecidableEq

inductive Reply (Q Hint : Type) where
  | invalid
  | candidate (t : Q) (hint : Hint)
  deriving DecidableEq

inductive Reason where
  | malformed | analysisFailure | noProgress | regression | noPlan
  deriving DecidableEq

inductive Decision (Q Key Op : Type) where
  | reject (why : Reason)
  | accept (plan : Finset Op) (next : State Q Key)
  deriving DecidableEq

structure Event (Q Key Op Hint : Type) where
  reply : Reply Q Hint
  decision : Decision Q Key Op
  deriving DecidableEq

inductive Tag where
  | clean | exhausted
  deriving DecidableEq

structure Result (Q Key Op Hint : Type) where
  last : Cursor Q Key
  tag : Tag
  log : List (Event Q Key Op Hint)
  deriving DecidableEq

abbrev Proposer (Q Key Op Hint : Type) :=
  Cursor Q Key → List (Event Q Key Op Hint) → Reply Q Hint

/-- Fixed executable environment. A hint may rank witnesses but cannot grant authority. -/
structure Env (Q Key Op Hint : Type) where
  analyze : Q → Option (Finset Key)
  candidateOps : Q → Finset Op
  enumerate : Q → Q → Hint → List (Finset Op)
  planCheck : Q → Q → Finset Op → Bool

/-- Independent declarative obligations and operator semantics. -/
structure Spec (Q Key Op Obl : Type) where
  obligation : Q → Obl → Prop
  holds : Q → Obl → Prop
  key : Q → Obl → Key
  planRel : Q → Q → Finset Op → Prop

variable {Q Key Op Hint Obl : Type}

def init (q : Q) (v : Finset Key) : Cursor Q Key := ⟨⟨q, v, ∅⟩, 0⟩

def Enabled (K : Nat) (c : Cursor Q Key) : Prop :=
  c.state.V ≠ ∅ ∧ c.j < K

def Terminal (K : Nat) (c : Cursor Q Key) (tag : Tag) : Prop :=
  (tag = .clean ∧ c.state.V = ∅) ∨
  (tag = .exhausted ∧ c.state.V ≠ ∅ ∧ c.j = K)

def fuel (K : Nat) (c : Cursor Q Key) : Nat := K * c.state.V.card - c.j

def countAccept (es : List (Event Q Key Op Hint)) : Nat :=
  es.countP fun e => match e.decision with
    | .reject _ => false
    | .accept _ _ => true

def recordedNext (c : Cursor Q Key) (e : Event Q Key Op Hint) : Cursor Q Key :=
  match e.decision with
  | .reject _ => ⟨c.state, c.j + 1⟩
  | .accept _ s => ⟨s, 0⟩

def Follow (P : Proposer Q Key Op Hint) (c : Cursor Q Key)
    (es : List (Event Q Key Op Hint)) : Prop :=
  ∀ pre e post, es = pre ++ e :: post →
    e.reply = P (pre.foldl recordedNext c) pre

variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)

def WF (s : State Q Key) : Prop :=
  E.analyze s.q = some s.V ∧ Disjoint s.V s.H

def A1 : Prop :=
  ∀ q v o, E.analyze q = some v → S.obligation q o → ¬ S.holds q o → S.key q o ∈ v

def Pass (q t : Q) (L : Finset Op) : Prop :=
  L.Nonempty ∧ L ⊆ E.candidateOps q ∧ E.planCheck q t L = true

def P2 : Prop :=
  ∀ q t L, Pass E q t L → S.planRel q t L

end PostSQLFix
