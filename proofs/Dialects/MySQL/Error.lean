import MySQL.Txt

/-!
# Errors and warnings

Error numbers, SQLSTATEs and message formats follow the MySQL 8.0 server
error reference.  Messages are built lazily: a theorem that only inspects
`Err.code` never forces the kernel to build the message text.

Code `0` with SQLSTATE `"LEAN0"` marks a construct the model does not cover
(`Err.unsupported`); it is never produced for a statement inside the
modelled fragment.
-/

namespace MySQL

structure Err where
  code : Nat
  state : String
  msg : String
deriving DecidableEq, Repr

inductive Level where
  | note | warning | error
deriving DecidableEq, Repr

structure Warning where
  level : Level
  code : Nat
  msg : String
deriving DecidableEq, Repr

namespace Err

local instance : Coe Txt String := ⟨Txt.toString⟩

private def q (t : Txt) : String := Txt.toString t
private def n (k : Nat) : String := Txt.toString (natT k)

def unsupported (what : String) : Err := ⟨0, "LEAN0", s!"not modelled: {what}"⟩

def parse (near : Txt) (line : Nat) : Err :=
  ⟨1064, "42000", s!"You have an error in your SQL syntax; check the manual that corresponds to your MySQL server version for the right syntax to use near '{q near}' at line {n line}"⟩
def dbCreateExists (db : Txt) : Err := ⟨1007, "HY000", s!"Can't create database '{q db}'; database exists"⟩
def dbDropExists (db : Txt) : Err := ⟨1008, "HY000", s!"Can't drop database '{q db}'; database doesn't exist"⟩
def noDb : Err := ⟨1046, "3D000", "No database selected"⟩
def badNull (c : Txt) : Err := ⟨1048, "23000", s!"Column '{q c}' cannot be null"⟩
def badDb (db : Txt) : Err := ⟨1049, "42000", s!"Unknown database '{q db}'"⟩
def tableExists (t : Txt) : Err := ⟨1050, "42S01", s!"Table '{q t}' already exists"⟩
def badTable (t : Txt) : Err := ⟨1051, "42S02", s!"Unknown table '{q t}'"⟩
def nonUniq (c : Txt) (place : String) : Err := ⟨1052, "23000", s!"Column '{q c}' in {place} is ambiguous"⟩
def badField (c : Txt) (place : String) : Err := ⟨1054, "42S22", s!"Unknown column '{q c}' in '{place}'"⟩
def wrongFieldWithGroup (k : Nat) (place : String) (col : Txt) : Err :=
  ⟨1055, "42000", s!"Expression #{n k} of {place} is not in GROUP BY clause and contains nonaggregated column '{q col}' which is not functionally dependent on columns in GROUP BY clause; this is incompatible with sql_mode=only_full_group_by"⟩
def wrongGroupField (c : Txt) : Err := ⟨1056, "42000", s!"Can't group on '{q c}'"⟩
def tooLongIdent (c : Txt) : Err := ⟨1059, "42000", s!"Identifier name '{q c}' is too long"⟩
def dupFieldName (c : Txt) : Err := ⟨1060, "42S21", s!"Duplicate column name '{q c}'"⟩
def dupEntry (v key : Txt) : Err := ⟨1062, "23000", s!"Duplicate entry '{q v}' for key '{q key}'"⟩
def nonUniqTable (t : Txt) : Err := ⟨1066, "42000", s!"Not unique table/alias: '{q t}'"⟩
def invalidDefault (c : Txt) : Err := ⟨1067, "42000", s!"Invalid default value for '{q c}'"⟩
def multiplePriKey : Err := ⟨1068, "42000", "Multiple primary key defined"⟩
def keyColumnMissing (c : Txt) : Err := ⟨1072, "42000", s!"Key column '{q c}' doesn't exist in table"⟩
def tooBigFieldLength (c : Txt) (mx : Nat) : Err :=
  ⟨1074, "42000", s!"Column length too big for column '{q c}' (max = {n mx}); use BLOB or TEXT instead"⟩
def wrongAutoKey : Err :=
  ⟨1075, "42000", "Incorrect table definition; there can be only one auto column and it must be defined as a key"⟩
def noTablesUsed : Err := ⟨1096, "HY000", "No tables used"⟩
def blobCantHaveDefault (c : Txt) : Err :=
  ⟨1101, "42000", s!"BLOB, TEXT, GEOMETRY or JSON column '{q c}' can't have a default value"⟩
def fieldSpecifiedTwice (c : Txt) : Err := ⟨1110, "42000", s!"Column '{q c}' specified twice"⟩
def invalidGroupFuncUse : Err := ⟨1111, "HY000", "Invalid use of group function"⟩
def wrongValueCountOnRow (r : Nat) : Err := ⟨1136, "21S01", s!"Column count doesn't match value count at row {n r}"⟩
def mixOfGroupFuncAndFields (k : Nat) (place : String) (col : Txt) : Err :=
  ⟨1140, "42000", s!"In aggregated query without GROUP BY, expression #{n k} of {place} contains nonaggregated column '{q col}'; this is incompatible with sql_mode=only_full_group_by"⟩
def noSuchTable (db t : Txt) : Err := ⟨1146, "42S02", s!"Table '{q db}.{q t}' doesn't exist"⟩
def blobKeyWithoutLength (c : Txt) : Err :=
  ⟨1170, "42000", s!"BLOB/TEXT column '{q c}' used in key specification without a key length"⟩
def primaryCantHaveNull : Err :=
  ⟨1171, "42000", "All parts of a PRIMARY KEY must be NOT NULL; if you need NULL in a key, use UNIQUE instead"⟩
def wrongNumberOfColumnsInSelect : Err :=
  ⟨1222, "21000", "The used SELECT statements have a different number of columns"⟩
def wrongValueForVar (var v : Txt) : Err := ⟨1231, "42000", s!"Variable '{q var}' can't be set to the value of '{q v}'"⟩
def unknownSystemVariable (var : Txt) : Err := ⟨1193, "HY000", s!"Unknown system variable '{q var}'"⟩
def readOnlyVar (var : Txt) : Err := ⟨1238, "HY000", s!"Variable '{q var}' is a read only variable"⟩
def operandColumns (k : Nat) : Err := ⟨1241, "21000", s!"Operand should contain {n k} column(s)"⟩
def subqueryNo1Row : Err := ⟨1242, "21000", "Subquery returns more than 1 row"⟩
def derivedMustHaveAlias : Err := ⟨1248, "42000", "Every derived table must have its own alias"⟩
def outOfRange (c : Txt) (r : Nat) : Err := ⟨1264, "22003", s!"Out of range value for column '{q c}' at row {n r}"⟩
def dataTruncated (c : Txt) (r : Nat) : Err := ⟨1265, "01000", s!"Data truncated for column '{q c}' at row {n r}"⟩
def truncatedWrongValue (ty v : Txt) : Err := ⟨1292, "22007", s!"Truncated incorrect {q ty} value: '{q v}'"⟩
def funcNotExist (db f : Txt) : Err := ⟨1305, "42000", s!"FUNCTION {q db}.{q f} does not exist"⟩
def noDefaultForField (c : Txt) : Err := ⟨1364, "HY000", s!"Field '{q c}' doesn't have a default value"⟩
def divisionByZero : Err := ⟨1365, "22012", "Division by 0"⟩
def truncatedWrongValueForField (ty v c : Txt) (r : Nat) : Err :=
  ⟨1366, "HY000", s!"Incorrect {q ty} value: '{q v}' for column '{q c}' at row {n r}"⟩
def dataTooLong (c : Txt) (r : Nat) : Err := ⟨1406, "22001", s!"Data too long for column '{q c}' at row {n r}"⟩
def tooBigScale (s : Nat) (c : Txt) : Err :=
  ⟨1425, "42000", s!"Too big scale {n s} specified for column '{q c}'. Maximum is 30."⟩
def tooBigPrecision (p : Nat) (c : Txt) : Err :=
  ⟨1426, "42000", s!"Too-big precision {n p} specified for '{q c}'. Maximum is 65."⟩
def mBiggerThanD (c : Txt) : Err :=
  ⟨1427, "42000", s!"For float(M,D), double(M,D) or decimal(M,D), M must be >= D (column '{q c}')."⟩
def wrongParamCountNative (f : Txt) : Err :=
  ⟨1582, "42000", s!"Incorrect parameter count in the call to native function '{q f}'"⟩
def funcInexistentNameCollision (db f : Txt) : Err :=
  ⟨1630, "42000", s!"FUNCTION {q db}.{q f} does not exist. Check the 'Function Name Parsing and Resolution' section in the Reference Manual"⟩
def dataOutOfRange (ty expr : Txt) : Err := ⟨1690, "22003", s!"{q ty} value is out of range in '{q expr}'"⟩
def fieldInOrderNotSelect (k : Nat) (col : Txt) : Err :=
  ⟨3065, "HY000", s!"Expression #{n k} of ORDER BY clause is not in SELECT list, references column '{q col}' which is not in SELECT list; this is incompatible with DISTINCT"⟩

/-- Turn an error into a warning of the same code (used by `IGNORE` and non-strict mode). -/
def toWarning (e : Err) : Warning := ⟨.warning, e.code, e.msg⟩

end Err
end MySQL
