import EngineeringRebindRetry
import Bridge.Checker
/-! The archived retry model filters equal column refs. On each explicit
    equality of its two-table fixture, apply the later role test as well.
    Nothing is filtered based on a label or on observed Python output. -/
set_option autoImplicit false
namespace GuardedRetry
open EngineeringRebindRetry
def ref (x : EngineeringRebindRetry.Ref) : Bridge.Ref := ⟨x.1,x.2⟩
def roleOK (p : Plan) : Piece → Bool
  | .eq l r =>
    Bridge.link [⟨"t","x"⟩,⟨"u","y"⟩] "y"
      ⟨ref l.key.2, ref r.key.2⟩ ⟨ref (replaceAt p l),ref (replaceAt p r)⟩
  | _ => true

def guarded (f : Fixture) := (plans f.db f.sql).filter fun p => f.sql.all (roleOK p)

theorem exact (f : Fixture) (p : Plan) :
    p ∈ guarded f ↔ p ∈ plans f.db f.sql ∧ ∀ x ∈ f.sql, roleOK p x = true := by
  simp [guarded]

theorem uniform (f : Fixture) (p : Plan) (_ : p ∈ guarded f) :
    consistent (materialize p (f.sql.flatMap Piece.sites)) = true :=
  EngineeringRebindRetry.uniform _ _

def dump : IO Unit := do
  for f in corpus do
    let qs := (guarded f).map fun p => renderPlan p f.sql
    IO.println (String.intercalate "\t" ([f.label,original f.sql,draft f.sql] ++ qs))

#print axioms exact
#print axioms uniform
end GuardedRetry
