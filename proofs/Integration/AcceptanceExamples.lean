import PostSQLFixGuarantees
set_option autoImplicit false

/- Concrete runs of the mixed-rule model with synthetic receipts. The
   renderer labels the modeled states. It does not evaluate SQL. -/
namespace Guarantees.Examples
open AC AbstractAC AbstractAC.Mixed DialectAcceptance

def finalSQL := "SELECT CAST(u.x AS SIGNED) FROM t JOIN u ON t.id=u.id WHERE t.id=1"
def otherSQL := "SELECT u.x FROM t WHERE t.id=1"

def job : Instance Query Offer Fault Op Loc Val :=
  { demo with
    job := {demo.job with original := otherSQL, text := fun x => if x = t then finalSQL else otherSQL}
    receipt := fun s sql => s.here = t ∧ sql = finalSQL
    observed := fun p sql => sql == finalSQL && p.here == t }

/-- The enriched view supplies evidence for analysis. Accidentally using
    it for grants would authorize a cast unavailable at the proposal root. -/
def setup : Setup Bool Unit Unit Query Fault Op where
  schema := ⟨false, ⟨some (), some (), none⟩⟩
  config := ⟨none, false⟩
  derive _ _ _ := true
  analyze enriched _ _ x := if enriched then demo.analyze x else none
  allow enriched x op := enriched || checks.granted x op

abbrev boundJob := bindSchema setup job

theorem rules : RuleLaws boundJob.contract boundJob.checks :=
  AbstractWork.MixedProof.localLaws

theorem adapters : AdapterLaws boundJob where
  entry := AbstractWork.MixedRunProof.laws.entry
  domain := AbstractWork.MixedRunProof.laws.domain
  identity := AbstractWork.MixedRunProof.laws.identity
  migration := AbstractWork.MixedRunProof.laws.migration
  stamp := by
    intro s p a ⟨eq, _, _, clock, _⟩
    change (a.clock == p.spent && a.fromQ == p.here) = true ↔ s.here = a.fromQ ∧ s.spent = a.clock
    rw [eq, clock, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, and_comm]
    exact and_congr eq_comm eq_comm
  execution := by
    intro s p _ ⟨eq, _⟩ _ _ _
    change (_ == finalSQL && p.here == t) = true ↔ _
    rw [eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, and_comm]
    rfl

theorem sqliteRun (log : Tape (List SQLiteReceipt.Step)) : Integrated setup job sqlite log :=
  PostSQLFix.guarantees.sqlite.integrated setup job log rules adapters

theorem mysqlRun (log : Tape (Option MySQLReceipt.Result)) : Integrated setup job mysql log :=
  PostSQLFix.guarantees.mysql.integrated setup job log rules adapters

def run {D : Type} (d : Evidence D) (n : Nat) (sql : String) (receipt : D) :=
  let tape := fun k => if k == n then some (sql, receipt) else none
  monitor boundJob.job (services (attach boundJob d tape))

def fetched : Option MySQLReceipt.Result := some ⟨1, some 0, []⟩

#guard run sqlite 1 finalSQL [.done] [one] == some finalSQL
#guard run mysql 1 finalSQL fetched [one] == some finalSQL
#guard run sqlite 2 finalSQL [.row,.done] [partialOffer,finish] == some finalSQL
#guard run mysql 2 finalSQL fetched [partialOffer,finish] == some finalSQL
#guard run sqlite 1 finalSQL [.row,.fault] [one] == none
#guard run mysql 1 finalSQL fetched [partialOffer,finish] == none
#guard run mysql 2 otherSQL fetched [partialOffer,finish] == none
#guard run mysql 1 finalSQL fetched [lateOffer] == none
#guard run sqlite 1 finalSQL [.done] [unsafeOffer] == none
#guard run mysql 2 finalSQL fetched [unsafeOffer,again] == some finalSQL

#print axioms sqliteRun
#print axioms mysqlRun
end Guarantees.Examples
