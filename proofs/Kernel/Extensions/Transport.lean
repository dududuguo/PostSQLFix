import PostSQLFix

/-! Renaming the representation consistently must preserve decisions. These
    targets do not identify arbitrary SQL rewrites with renamings. In particular
    a CTE lift needs its own evidence for the source correspondence. -/
set_option autoImplicit false
namespace PostSQLFix.Extensions.Transport

variable {Q Key Op Hint : Type}

structure Renaming (Q Key Op Hint : Type) where
  query : Q → Q
  key : Key ↪ Key
  op : Op ↪ Op
  hint : Hint → Hint

variable (ρ : Renaming Q Key Op Hint)

def state (s : State Q Key) : State Q Key :=
  ⟨ρ.query s.q, s.V.map ρ.key, s.H.map ρ.key⟩

def cursor (c : Cursor Q Key) : Cursor Q Key := ⟨state ρ c.state, c.j⟩

def reply : Reply Q Hint → Reply Q Hint
  | .invalid => .invalid
  | .candidate t h => .candidate (ρ.query t) (ρ.hint h)

def decision : Decision Q Key Op → Decision Q Key Op
  | .reject why => .reject why
  | .accept L t => .accept (L.map ρ.op) (state ρ t)

def event (e : Event Q Key Op Hint) : Event Q Key Op Hint :=
  ⟨reply ρ e.reply, decision ρ e.decision⟩

def result (z : Result Q Key Op Hint) : Result Q Key Op Hint :=
  ⟨cursor ρ z.last, z.tag, z.log.map (event ρ)⟩

variable (E F : Env Q Key Op Hint)

/-- Four checkable obligations on the components only. In particular this
    predicate mentions neither gate nor run. Preserve order for exact replay. -/
def Compatible : Prop :=
  (∀ q, F.analyze (ρ.query q) = (E.analyze q).map (Finset.map ρ.key)) ∧
  (∀ q, F.candidateOps (ρ.query q) = (E.candidateOps q).map ρ.op) ∧
  (∀ q t h, F.enumerate (ρ.query q) (ρ.query t) (ρ.hint h) =
    (E.enumerate q t h).map (Finset.map ρ.op)) ∧
  (∀ q t L, F.planCheck (ρ.query q) (ρ.query t) (L.map ρ.op) = E.planCheck q t L)

def Coupled (P P' : Proposer Q Key Op Hint) : Prop :=
  ∀ c es, P' (cursor ρ c) (es.map (event ρ)) = reply ρ (P c es)

variable [DecidableEq Key] [DecidableEq Op]

def GateTransport : Prop :=
  Compatible ρ E F →
  ∀ s r, gate F (state ρ s) (reply ρ r) = decision ρ (gate E s r)

def RunTransport : Prop :=
  Compatible ρ E F →
  ∀ K q P P', Coupled ρ P P' →
    run F K (ρ.query q) P' = (run E K q P).map (result ρ)

variable [DecidableEq Q] [DecidableEq Hint]

/-- Forward preservation requires no injectivity of query or hint.
    A lossy query encoding can hide a forged terminal state on reflection. -/
def ReplayTransport : Prop :=
  Compatible ρ E F →
  ∀ K q z, replay E K q z = true → replay F K (ρ.query q) (result ρ z) = true

def ReplayReflection : Prop :=
  Compatible ρ E F → Function.Injective ρ.query →
  ∀ K q z, replay F K (ρ.query q) (result ρ z) = true → replay E K q z = true

def TransportTargets : Prop :=
  GateTransport ρ E F ∧ RunTransport ρ E F ∧
  ReplayTransport ρ E F ∧ ReplayReflection ρ E F

end PostSQLFix.Extensions.Transport
