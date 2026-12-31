import Fidelity.Machine
import Fidelity.Wire
set_option autoImplicit false
namespace Fidelity.EndToEnd
open Suite PostSQLFix.Transport FrontierLab Recovery
open Negative Machine
structure Proposed where
  src : Keys.SQL
  dst : Keys.SQL
  query : Query
def Encodes (E : Environment) (c : Keys.Codec) (p : Proposed) :=
  p.query.src = c.state p.src.lex ∧ p.query.dst = c.state p.dst.lex ∧
  p.query.request.sourceText = p.src.text ∧ p.query.request.candidateText = p.dst.text ∧
  p.query.request.proposal.source = p.src.tree ∧ p.query.request.proposal.sql = p.dst.tree ∧
  p.query.data.current = p.src.tree ∧ inEpoch E p.query = true
def initial (c : Keys.Codec) (s : Keys.SQL) (xs : List Wire.Row) (cp : Replay.Checkpoint) : State :=
  ⟨⟨cp.tip,c.state s.lex :: ((xs.filter fun x => x.grant.isSome).map fun x =>
    c.state (x.dst.getD s).lex)⟩,Meter.bills cp.charges [],[],[]⟩
structure Batch where
  digest : String → String
  root : Keys.SQL
  job : Publish.Job
  prior : List Wire.Row
  codec : Keys.Codec
  cp : Replay.Checkpoint
  offers : List Proposed
def start (b : Batch) := initial b.codec b.root b.prior b.cp
def requests (b : Batch) := b.offers.map Proposed.query
def allKeys (b : Batch) := b.prior.map (fun x => x.src.lex) ++ b.offers.map (fun x => x.src.lex)
def lim (b : Batch) := (Publish.cfg b.job).lim
def Certified (b : Batch) (t : State) :=
  Wire.checked b.digest b.root b.job b.prior = some b.cp ∧ Keys.Faithful b.codec ∧
  Keys.Agree b.codec b.job.keys (Wire.corpus b.prior) ∧
  (∀ p ∈ b.offers, Encodes b.job.env b.codec p) ∧
  Linked b.job.env (lim b) (start b) (requests b) t
structure Goals : Prop where
  origin : ∀ b t, Certified b t → Recovery.Path b.job.env b.job.root t.point.session
  sameRun : ∀ b t log, Certified b t →
    scan (lim b) (cached b.job.env (build b.job.env log)) (start b) (requests b) = some t
  paid : ∀ b t, Certified b t →
    t.bill.spent = b.prior.length + b.offers.length ∧ t.bill.trials = b.offers.length
  perLex : ∀ b t, Certified b t → ∀ k, t.bill.used (b.codec.state k) = (allKeys b).count k
  cap : ∀ b t, Certified b t → ∀ k, (allKeys b).count k ≤ b.job.policy.perState
  total : ∀ b t, Certified b t → (allKeys b).length ≤ (lim b).hard ∧ b.offers.length ≤ b.job.policy.extra
  initialKey : ∀ b t, Certified b t → b.codec.state b.root.lex ∈ t.point.visited
  visited : ∀ b t, Certified b t → ∀ x ∈ b.prior, x.grant.isSome →
    ∀ y, x.dst = some y → b.codec.state y.lex ∈ t.point.visited
  priorRepeat : ∀ b t, Certified b t → ∀ p ∈ b.offers,
    b.codec.state p.dst.lex ∈ (start b).point.visited → decideStep b.job.env p.query = none
  committed : ∀ b t, Certified b t → ∀ p ∈ b.offers, ∀ u,
    decideStep b.job.env p.query = some u → u.session.current = p.dst.tree ∧ p.src.lex ≠ p.dst.lex
  refuseSwap : ∀ b t, Certified b t → ∀ p ∈ b.offers, ∀ q, compatibleKey q p.query →
    q.request.candidateText = p.dst.text ∧ q.request.sourceText = p.src.text
  gate : ∀ b t, Certified b t → synced b.job.env b.job.root →
    synced b.job.env t.point.session ∧ Disjoint (active t.point.session.ledger) b.job.root.ledger.history
  acceptedBound : ∀ b t, Certified b t →
    b.cp.parents.length + t.accepted.length + (active t.point.session.ledger).card ≤
    (active b.job.root.ledger).card
  ticket : ∀ b t, Certified b t → active t.point.session.ledger = ∅ →
    Model.CleanReceipt b.job.env b.job.root t.point.session
  witness : ∀ c : Keys.Codec, Keys.Faithful c → ∃ b t, b.codec = c ∧ Certified b t ∧
    b.job.env = Diamond.world ∧ b.job.root = Diamond.root ∧ b.prior.length = 1 ∧
    b.offers.length = 3 ∧ t.accepted.length = 3 ∧ t.point.session.current = Diamond.qD ∧
    active t.point.session.ledger = ∅
end Fidelity.EndToEnd
