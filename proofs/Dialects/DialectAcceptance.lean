import AbstractWork.Runtime
import MySQLReceipt
import SQLiteReceipt
set_option autoImplicit false

/- A tape belongs to one job and database snapshot. Index it by charged
   attempt, including rejections. The recorded SQL must match byte for byte.
   Both refinements are evaluated inside replay, before terminal commit. -/
namespace DialectAcceptance
open AC AbstractAC

structure Evidence (D : Type) where
  check : String → D → Bool
  valid : String → D → Prop
  exact : ∀ sql r, check sql r = true ↔ valid sql r

def sqlite : Evidence (List SQLiteReceipt.Step) :=
  ⟨fun _ => SQLiteReceipt.drained,
   fun _ xs => ∃ n, xs = List.replicate n SQLiteReceipt.Step.row ++ [.done],
   fun _ => SQLiteReceipt.drained_iff⟩

def mysql : Evidence (Option MySQLReceipt.Result) :=
  ⟨MySQLReceipt.check, MySQLReceipt.Valid, MySQLReceipt.check_iff⟩

abbrev Tape (D : Type) := Nat → Option (String × D)

variable {D Q A F R L V : Type}

def agrees (d : Evidence D) (log : Tape D) (n : Nat) (sql : String) : Bool :=
  match log n with
  | none => false
  | some (text, r) => text == sql && d.check sql r

theorem agrees_iff (d : Evidence D) (log : Tape D) (n : Nat) (sql : String) :
    agrees d log n sql = true ↔ ∃ r, log n = some (sql, r) ∧ d.valid sql r := by
  unfold agrees
  cases h : log n with
  | none => simp
  | some pair =>
    obtain ⟨t, r⟩ := pair
    by_cases he : t = sql <;> simp [he, d.exact]

variable (e : Instance Q A F R L V)

def attach (d : Evidence D) (log : Tape D) : Instance Q A F R L V :=
  { e with
    observed := fun p sql => e.observed p sql && agrees d log p.spent sql
    receipt := fun s sql => e.receipt s sql ∧
      ∃ r, log s.spent = some (sql, r) ∧ d.valid sql r }

private theorem sameStamp [DecidableEq F] (d : Evidence D) (log : Tape D)
    (xs : List Q) (q : Q) :
    stampHistory (attach e d log) xs q = stampHistory e xs q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => rw [stampHistory, stampHistory, ih]; rfl

private theorem sameEncoding [DecidableEq F] (d : Evidence D) (log : Tape D)
    {s : Prefix Q} {p : Point Q F} (h : encodes (attach e d log) s p) :
    encodes e s p := by
  unfold encodes at *
  rwa [sameStamp] at h

variable [DecidableEq F]

theorem adapter (d : Evidence D) (log : Tape D) (ha : AdapterLaws e) :
    AdapterLaws (attach e d log) where
  entry := ha.entry
  domain := ha.domain
  identity := ha.identity
  stamp := fun s p a h => ha.stamp s p a (sameEncoding e d log h)
  migration := ha.migration
  execution := by
    intro s p orig enc valid changed textChanged
    have h := sameEncoding e d log enc
    change (e.observed p (e.job.text s.here) && agrees d log p.spent (e.job.text s.here)) = true ↔ _
    rw [Bool.and_eq_true, ha.execution s p orig h valid changed textChanged, agrees_iff, h.2.2.2.1]
    rfl

variable [DecidableEq Q]

/-- The SQLite execution must reach DONE, even after a nonempty prefix. -/
theorem sqlite_accept (log : Tape (List SQLiteReceipt.Step))
    (hr : RuleLaws e.contract e.checks) (ha : AdapterLaws e) (offers : List A) (sql : String) :
    monitor e.job (services (attach e sqlite log)) offers = some sql ↔
    Accept e.job { meaning e with
      observedSuccess := fun s text => e.receipt s text ∧
        ∃ trace, log s.spent = some (text, trace) ∧
        ∃ n, trace = List.replicate n SQLiteReceipt.Step.row ++ [.done]} offers sql :=
  AbstractWork.exactAcceptance _ _ _ _ _ _ (attach e sqlite log) hr
    (adapter e sqlite log ha) offers sql

/-- A successful MySQL result in the parser fragment must also pass the
    GROUP_CONCAT warning check whenever the source triggers it. -/
theorem mysql_accept (log : Tape (Option MySQLReceipt.Result))
    (hr : RuleLaws e.contract e.checks) (ha : AdapterLaws e) (offers : List A) (sql : String) :
    monitor e.job (services (attach e mysql log)) offers = some sql ↔
    Accept e.job { meaning e with
      observedSuccess := fun s text => e.receipt s text ∧
        ∃ result, log s.spent = some (text, result) ∧ MySQLReceipt.Valid text result} offers sql :=
  AbstractWork.exactAcceptance _ _ _ _ _ _ (attach e mysql log) hr
    (adapter e mysql log ha) offers sql

#guard !(agrees sqlite (fun _ => some ("SELECT 1", [.done])) 1 "SELECT 2")
#guard !(agrees sqlite (fun n => if n == 1 then some ("SELECT 1", [.done]) else none)
          2 "SELECT 1")
#print axioms sqlite_accept
#print axioms mysql_accept
end DialectAcceptance
