import PostSQLFix.Basic

/-! Executable acceptance, bounded repair and operational prefixes. -/
set_option autoImplicit false
namespace PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)
variable [DecidableEq Key] [DecidableEq Op]

def gate (s : State Q Key) : Reply Q Hint → Decision Q Key Op
  | .invalid => .reject .malformed
  | .candidate t h =>
    match E.analyze t with
    | none => .reject .analysisFailure
    | some w =>
      if w.card ≥ s.V.card then .reject .noProgress
      else if (w ∩ s.H).card ≠ 0 then .reject .regression
      else
        let plans := E.enumerate s.q t h
        match plans.find? (fun L => decide (0 < L.card) &&
            decide (L ⊆ E.candidateOps s.q) && E.planCheck s.q t L) with
        | none => .reject .noPlan
        | some L => .accept L ⟨t, w, s.H ∪ (s.V \ w)⟩

def advance (c : Cursor Q Key) (r : Reply Q Hint) :
    Event Q Key Op Hint × Cursor Q Key :=
  let e : Event Q Key Op Hint := ⟨r, gate E c.state r⟩
  (e, recordedNext c e)

/-- The zero-fuel fallback is unreachable at an enabled cursor from init.
    K1a must establish this, including the exact exhausted retry count. -/
def drive (K : Nat) (P : Proposer Q Key Op Hint) :
    Nat → Cursor Q Key → List (Event Q Key Op Hint) → Result Q Key Op Hint
  | 0, c, es => ⟨c, if c.state.V.card = 0 then .clean else .exhausted, es⟩
  | n+1, c, es =>
    if c.state.V.card = 0 then ⟨c, .clean, es⟩
    else if c.j ≥ K then ⟨c, .exhausted, es⟩
    else
      let (e, d) := advance E c (P c es)
      drive K P n d (es ++ [e])

def run (K : Nat) (q : Q) (P : Proposer Q Key Op Hint) : Option (Result Q Key Op Hint) :=
  (E.analyze q).map fun v => drive E K P (K * v.card) (init q v) []

/-- Operational prefixes. Neither specification soundness nor termination
    is baked into this relation. Replies are arbitrary. -/
inductive Execution (K : Nat) :
    Cursor Q Key → List (Event Q Key Op Hint) → Cursor Q Key → Prop
  | nil (c : Cursor Q Key) : Execution K c [] c
  | cons {c d f : Cursor Q Key} {e : Event Q Key Op Hint} {es : List (Event Q Key Op Hint)}
      (enabled : Enabled K c) (computed : advance E c e.reply = (e,d))
      (rest : Execution K d es f) : Execution K c (e :: es) f

/-- Shared numerical lemma. No A1, P2, SQL semantics, or history theorem. -/
def AcceptedDecrease : Prop :=
  ∀ s r L t, gate E s r = .accept L t → t.V.card < s.V.card

end PostSQLFix
