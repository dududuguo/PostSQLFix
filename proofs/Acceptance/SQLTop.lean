import SQLSpec
import Monitor
set_option autoImplicit false
namespace AC.SQL
open P0

def cursor (p : Point Query Fault) : Cursor :=
  ⟨p.here,p.retired,p.commits,p.retries,p.spent⟩

def services (d : Driver) : Services Query Offer Fault :=
  let c := P0.Text.context d
  { failed := ((fetch c (start c).point).map Receipt.result == some .sql)
    analyze := fun q => if Eval.supported d.db q then
                           some ((sites q).filterMap (Eval.broken d.db q)) else none
    current := fun p a => a.source == request c (cursor p)
    edit := fun q a => Eval.frameOK d.db q a.target
    links := fun q a => Eval.verify d.db q a.target a.proof
    executed := fun p sql =>
      sql == P0.Text.textFor d p.here &&
      match fetch c (cursor p) with
      | some r => success r.result
      | none => false }

def decideSQL (d : Driver) (xs : List Offer) : Option String :=
  AC.monitor (job d) (services d) xs

/-- The single top-level proof obligation. No admissibility, faithful
    adapter, clean terminal state, valid trace or good response is assumed.
    The second conjunct checks the larger P0 machine on exactly the same input. -/
def ExactAcceptance : Prop :=
  ∀ (d : Driver) (xs : List Offer),
    (∀ sql, decideSQL d xs = some sql ↔ Accepts d xs sql) ∧
    P0.Text.output d xs = (decideSQL d xs).getD d.original

end AC.SQL
