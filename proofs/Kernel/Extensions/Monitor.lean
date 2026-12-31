import PostSQLFix

/-! Further proof targets for the frozen operational kernel. No SQL assumptions. -/
set_option autoImplicit false
namespace PostSQLFix.Extensions

variable {Q Key Op Hint : Type}
variable (E : Env Q Key Op Hint) [DecidableEq Key] [DecidableEq Op]

/-- One observable commitment per accepted proposal. Hints and plan identities
    are intentionally absent. We compare states, not transcripts or billing. -/
def commits (es : List (Event Q Key Op Hint)) : List Q :=
  es.filterMap fun e => match e.decision with
    | .reject _ => none
    | .accept _ s => some s.q

/-- Inserting rejected proposals or changing witnesses cannot alter committed
    states if the sequence of accepted candidate queries stays the same. -/
def CommitDeterminism : Prop :=
  ∀ k l (a b c d : Cursor Q Key) xs ys,
    a.state = b.state →
    Execution E k a xs c → Execution E l b ys d →
    commits xs = commits ys → c.state = d.state

/-- A failed run at a smaller budget has a prefix in the larger one.
    Both invocations must use the very same history-dependent function P. -/
def BudgetExtension : Prop :=
  ∀ k l q (P : Proposer Q Key Op Hint) z,
    k ≤ l → run E k q P = some z →
    ∃ z', run E l q P = some z' ∧
      (∃ suffix, z'.log = z.log ++ suffix ∧ Execution E l z.last suffix z'.last) ∧
      (z.tag = .clean → z' = z)

/-- Maximum number of distinct active or retired keys. Count keys, not bytes.
    Only strict descent and history disjointness are needed. -/
def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + (n+1)

def HistorySpace : Prop :=
  ∀ K c es d, Execution E K c es d →
    d.state.H.card + triangle d.state.V.card ≤
      c.state.H.card + triangle c.state.V.card

/-- If analysis is deterministic, returning to the same CQS after at least
    one accepted step is impossible, even with unboundedly many syntactic replies. -/
def NoCommitCycle : Prop :=
  ∀ K (c : Cursor Q Key) es d,
    WF E c.state → Execution E K c es d →
    (d.state.q = c.state.q ↔ countAccept es = 0)

def permits (s : State Q Key) (r : Reply Q Hint) : Prop :=
  ∃ L t, gate E s r = .accept L t

/-- A candidate is otherwise feasible when some enumerated witness passes
    BEFORE history is considered. No reference to gate in this predicate. -/
def feasible (q : Q) (v : Finset Key) (t : Q) (h : Hint) (w : Finset Key) : Prop :=
  E.analyze t = some w ∧ w.card < v.card ∧
  ∃ L ∈ E.enumerate q t h, Pass E q t L

/-- Exact one-step observational equivalence. Equal histories are sufficient
    but not necessary. Feasibility may exclude a distinguishing candidate. -/
def HistoryDistinguishability : Prop :=
  ∀ (q : Q) v h₁ h₂, E.analyze q = some v →
    Disjoint v h₁ → Disjoint v h₂ →
    ((∀ r, permits E ⟨q,v,h₁⟩ r ↔ permits E ⟨q,v,h₂⟩ r) ↔
     (∀ t h w, feasible E q v t h w → (Disjoint w h₁ ↔ Disjoint w h₂)))

/-- Removing one resolved key changes the next decision exactly when that
    key is the only blocker of a feasible proposal. -/
def EssentialKey : Prop :=
  ∀ (s : State Q Key) x, WF E s → x ∈ s.H →
    ((∃ r, permits E {s with H := s.H.erase x} r ∧ ¬ permits E s r) ↔
     (∃ t h w, feasible E s.q s.V t h w ∧ w ∩ s.H = {x}))

/-- Jointly bounds the complete exposure of new keys despite allowing new
    violations at intermediate states. -/
def FreshKeyBound : Prop :=
  ∀ K q v es d, E.analyze q = some v → Execution E K (init q v) es d →
    (seen v es \ v).card ≤ triangle (v.card - 1)

def MonitorTargets : Prop :=
  CommitDeterminism E ∧ BudgetExtension E ∧ HistorySpace E ∧
  NoCommitCycle E ∧ HistoryDistinguishability E ∧ EssentialKey E ∧ FreshKeyBound E

end PostSQLFix.Extensions
