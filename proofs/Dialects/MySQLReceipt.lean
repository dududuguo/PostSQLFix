import MySQL
import MySQLReceipts
set_option autoImplicit false

namespace MySQLReceipt
open MySQL

/-- The parser model covers a fragment. We accept one query, with at most
    whitespace after its statement terminator. -/
def parses (sql : String) : Bool :=
  let src := ofString sql
  match lexStmt targetMode src with
  | .ok (ts, tail) =>
    tail.all isSpace && match parseStmt targetMode src ts with
      | .ok (.query _) => true
      | _ => false
  | .error _ => false

def Query (sql : String) : Prop :=
  ∃ tokens, lexStmt targetMode (ofString sql) = .ok tokens ∧
    (∀ c ∈ tokens.2, isSpace c = true) ∧
    ∃ q, parseStmt targetMode (ofString sql) tokens.1 = .ok (.query q)

theorem parses_iff (sql : String) : parses sql = true ↔ Query sql := by
  unfold parses Query
  dsimp only
  cases h : lexStmt targetMode (ofString sql) with
  | error => simp
  | ok pair =>
    obtain ⟨ts, tail⟩ := pair
    simp only [Except.ok.injEq, exists_eq_left', Bool.and_eq_true, List.all_eq_true]
    cases p : parseStmt targetMode (ofString sql) ts with
    | error => simp
    | ok st => cases st <;> simp

/-- The outer option represents a fully fetched result. A successful empty
    result has zero rows. The warning count can be unavailable. -/
structure Result where
  rowCount : Nat
  warningCount : Option Nat
  codes : List Nat

def checksWarnings (sql : String) := sql.toLower.contains "group_concat"

def check (sql : String) : Option Result → Bool
  | none => false
  | some r =>
    parses sql && (!checksWarnings sql ||
      r.warningCount.any (fun n => MySQLReceipts.pass true true n r.codes))

def Valid (sql : String) (result : Option Result) : Prop :=
  Query sql ∧ ∃ r, result = some r ∧ (checksWarnings sql = true →
    r.warningCount = some r.codes.length ∧ 1260 ∉ r.codes)

theorem check_iff (sql : String) (r : Option Result) :
    check sql r = true ↔ Valid sql r := by
  cases r with
  | none => simp [check, Valid]
  | some r =>
    cases h : checksWarnings sql <;> cases hw : r.warningCount <;>
      simp [check, Valid, parses_iff, h, hw, MySQLReceipts.exact_receipt]

#guard parses "SELECT 1 FROM DUAL"
#guard !parses "SELECT 1; SELECT 2"
#guard !parses "DELETE FROM t"
#guard check "SELECT GROUP_CONCAT(a) FROM t" (some ⟨1, some 0, []⟩)
#guard !check "SELECT GROUP_CONCAT(a) FROM t" (some ⟨1, some 1, [1260]⟩)
#guard !check "SELECT GROUP_CONCAT(a) FROM t" (some ⟨1, some 1, []⟩)
#guard !check "SELECT 1" none
#print axioms parses_iff
#print axioms check_iff
end MySQLReceipt
