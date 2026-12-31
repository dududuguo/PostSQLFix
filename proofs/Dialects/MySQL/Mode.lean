import MySQL.Txt

/-!
# `sql_mode` and server configuration

`sql_mode` is a bit set.  Bit positions follow the order in which MySQL
8.0 prints the variable (`SELECT @@sql_mode`), so rendering is a walk over
the bits from low to high.

The modelled server is `8.0.28-0ubuntu4` with
`sql_mode = 'ONLY_FULL_GROUP_BY,STRICT_TRANS_TABLES'` and
`lower_case_table_names = 1`.  Other modes can still be selected with
`SET sql_mode = ...`, which is how several theorems contrast strict and
non-strict behaviour.
-/

namespace MySQL

structure SqlMode where
  bits : Nat
deriving DecidableEq, Repr

namespace SqlMode

/-- Mode names in bit order (MySQL 8.0 `sql_mode_names`). Unused slots are `[]`. -/
def names : List Txt :=
  [ txt!"REAL_AS_FLOAT", txt!"PIPES_AS_CONCAT", txt!"ANSI_QUOTES", txt!"IGNORE_SPACE",
    txt!"NOT_USED", txt!"ONLY_FULL_GROUP_BY", txt!"NO_UNSIGNED_SUBTRACTION",
    txt!"NO_DIR_IN_CREATE", [], [], [], [], [], [], [], [], [], [],
    txt!"ANSI", txt!"NO_AUTO_VALUE_ON_ZERO", txt!"NO_BACKSLASH_ESCAPES",
    txt!"STRICT_TRANS_TABLES", txt!"STRICT_ALL_TABLES", txt!"NO_ZERO_IN_DATE",
    txt!"NO_ZERO_DATE", txt!"ALLOW_INVALID_DATES", txt!"ERROR_FOR_DIVISION_BY_ZERO",
    txt!"TRADITIONAL", [], txt!"HIGH_NOT_PRECEDENCE", txt!"NO_ENGINE_SUBSTITUTION",
    txt!"PAD_CHAR_TO_FULL_LENGTH", txt!"TIME_TRUNCATE_FRACTIONAL" ]

def bREAL_AS_FLOAT : Nat := 0
def bPIPES_AS_CONCAT : Nat := 1
def bANSI_QUOTES : Nat := 2
def bIGNORE_SPACE : Nat := 3
def bONLY_FULL_GROUP_BY : Nat := 5
def bNO_UNSIGNED_SUBTRACTION : Nat := 6
def bANSI : Nat := 18
def bNO_AUTO_VALUE_ON_ZERO : Nat := 19
def bNO_BACKSLASH_ESCAPES : Nat := 20
def bSTRICT_TRANS_TABLES : Nat := 21
def bSTRICT_ALL_TABLES : Nat := 22
def bNO_ZERO_IN_DATE : Nat := 23
def bNO_ZERO_DATE : Nat := 24
def bERROR_FOR_DIVISION_BY_ZERO : Nat := 26
def bTRADITIONAL : Nat := 27
def bHIGH_NOT_PRECEDENCE : Nat := 29
def bNO_ENGINE_SUBSTITUTION : Nat := 30

@[inline] def has (m : SqlMode) (b : Nat) : Bool := !Nat.beq (Nat.land (Nat.shiftRight m.bits b) 1) 0

def onlyFullGroupBy (m : SqlMode) : Bool := m.has bONLY_FULL_GROUP_BY
def strictTrans (m : SqlMode) : Bool := m.has bSTRICT_TRANS_TABLES
def strictAll (m : SqlMode) : Bool := m.has bSTRICT_ALL_TABLES
/-- "Strict SQL mode" means STRICT_TRANS_TABLES or STRICT_ALL_TABLES. -/
def strict (m : SqlMode) : Bool := m.strictTrans || m.strictAll
def ansiQuotes (m : SqlMode) : Bool := m.has bANSI_QUOTES
def pipesAsConcat (m : SqlMode) : Bool := m.has bPIPES_AS_CONCAT
def noBackslashEscapes (m : SqlMode) : Bool := m.has bNO_BACKSLASH_ESCAPES
def highNotPrecedence (m : SqlMode) : Bool := m.has bHIGH_NOT_PRECEDENCE
def errorForDivByZero (m : SqlMode) : Bool := m.has bERROR_FOR_DIVISION_BY_ZERO
def noUnsignedSubtraction (m : SqlMode) : Bool := m.has bNO_UNSIGNED_SUBTRACTION
def noAutoValueOnZero (m : SqlMode) : Bool := m.has bNO_AUTO_VALUE_ON_ZERO

def ofBits (bs : List Nat) : SqlMode := ⟨bs.foldl (fun acc b => Nat.lor acc (2 ^ b)) 0⟩

/-- Bits set by the combination modes. -/
def ansiBits : List Nat :=
  [bREAL_AS_FLOAT, bPIPES_AS_CONCAT, bANSI_QUOTES, bIGNORE_SPACE, bONLY_FULL_GROUP_BY, bANSI]
def traditionalBits : List Nat :=
  [bSTRICT_TRANS_TABLES, bSTRICT_ALL_TABLES, bNO_ZERO_IN_DATE, bNO_ZERO_DATE,
   bERROR_FOR_DIVISION_BY_ZERO, bTRADITIONAL, bNO_ENGINE_SUBSTITUTION]

/-- Bits named by one (already trimmed) item of a `sql_mode` string. -/
def itemBits (item : Txt) : Option (List Nat) :=
  if ieq item txt!"ANSI" then some ansiBits
  else if ieq item txt!"TRADITIONAL" then some traditionalBits
  else if item.isEmpty then some []
  else
    match findIdx? (fun n => !n.isEmpty && ieq n item) names with
    | some i => if Nat.beq i 4 then none else some [i]
    | none => none

/-- Parse a `sql_mode` value such as `'ONLY_FULL_GROUP_BY,STRICT_TRANS_TABLES'`. -/
def parse (v : Txt) : Option SqlMode :=
  let items := (splitOn 44 v []).map trimT
  let rec go : List Txt → List Nat → Option (List Nat)
    | [], acc => some acc
    | i :: is, acc => match itemBits i with
      | some bs => go is (acc ++ bs)
      | none => none
  (go items []).map ofBits

/-- Render as `SELECT @@sql_mode` does. -/
def render (m : SqlMode) : Txt :=
  let rec go : List Txt → Nat → List Txt
    | [], _ => []
    | n :: ns, i => if !n.isEmpty && m.has i then n :: go ns (i + 1) else go ns (i + 1)
  joinT txt!"," (go names 0)

end SqlMode

/-- `sql_mode = 'ONLY_FULL_GROUP_BY,STRICT_TRANS_TABLES'`, the configuration being modelled. -/
def targetMode : SqlMode := SqlMode.ofBits [SqlMode.bONLY_FULL_GROUP_BY, SqlMode.bSTRICT_TRANS_TABLES]

/-- The MySQL 8.0 compiled-in default `sql_mode`, for comparison. -/
def defaultMode80 : SqlMode :=
  SqlMode.ofBits [SqlMode.bONLY_FULL_GROUP_BY, SqlMode.bSTRICT_TRANS_TABLES, SqlMode.bNO_ZERO_IN_DATE,
    SqlMode.bNO_ZERO_DATE, SqlMode.bERROR_FOR_DIVISION_BY_ZERO, SqlMode.bNO_ENGINE_SUBSTITUTION]

def serverVersion : Txt := txt!"8.0.28-0ubuntu4"

/-- `lower_case_table_names`; fixed at initialization, read-only afterwards. -/
def lowerCaseTableNames : Nat := 1

/-- `div_precision_increment` (default 4). -/
def divPrecisionIncrement : Nat := 4

end MySQL
