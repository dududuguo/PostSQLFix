import PostSQLFix.Kernel

/-! Deterministic replay and K2 proof targets. -/
set_option autoImplicit false
namespace PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)
variable [DecidableEq Key] [DecidableEq Op]
variable [DecidableEq Q] [DecidableEq Hint]

def replayFrom (K : Nat) : Cursor Q Key → List (Event Q Key Op Hint) → Option (Cursor Q Key)
  | c, [] => some c
  | c, e :: es =>
    if c.state.V.card = 0 ∨ c.j ≥ K then none
    else
      let (e', d) := advance E c e.reply
      if e = e' then replayFrom K d es else none

def replay (K : Nat) (q : Q) (z : Result Q Key Op Hint) : Bool :=
  match E.analyze q with
  | none => false
  | some v =>
    match replayFrom E K (init q v) z.log with
    | none => false
    | some c => decide (c = z.last) &&
      match z.tag with
      | .clean => decide (c.state.V.card = 0)
      | .exhausted => decide (0 < c.state.V.card ∧ c.j = K)

def K2a : Prop :=
  ∀ K q P z, run E K q P = some z → replay E K q z = true

def K2b : Prop :=
  ∀ K q z, replay E K q z = true →
    ∃ v P, E.analyze q = some v ∧ run E K q P = some z

def script (z : Result Q Key Op Hint) : Proposer Q Key Op Hint :=
  fun _ pre => match z.log[pre.length]? with
    | some e => e.reply
    | none => .invalid

def ExactReplay : Prop :=
  ∀ K q z, replay E K q z = true → run E K q (script z) = some z

end PostSQLFix
