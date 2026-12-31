import Extensions.Monitor

/-! Sharpness examples for the abstract bounds. This environment is a counting
    model only. It is deliberately not an SQL instance of PaperTargets. -/
set_option autoImplicit false
namespace PostSQLFix.Extensions.Bounds

abbrev Key := Nat × Nat

/-- Each level has an entirely fresh set of keys. -/
def level (n : Nat) : Finset Key :=
  ((List.range n).map (fun i => (n,i))).toFinset

def model : Env Nat Key Unit Unit where
  analyze n := some (level n)
  candidateOps _ := {()}
  enumerate _ _ _ := [{()}]
  planCheck q t _ := decide (t + 1 = q)

/-- Wait until the last available attempt in each state. -/
def lastTry (k : Nat) : Proposer Nat Key Unit Unit :=
  fun c _ => if c.j + 1 = k then .candidate (c.state.q - 1) () else .invalid

/-- ONE family of executions simultaneously attains all three upper bounds.
    The proposer here is chosen separately for each k. -/
def Sharp : Prop :=
  ∀ n k : Nat, 0 < k →
    ∃ z, run model k n (lastTry k) = some z ∧
      z.tag = .clean ∧ z.last.state.q = 0 ∧
      countAccept z.log = n ∧ z.log.length = n * k ∧
      z.last.state.H.card = triangle n ∧
      (seen (level n) z.log \ level n).card = triangle (n - 1)

end PostSQLFix.Extensions.Bounds
