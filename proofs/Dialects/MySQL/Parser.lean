import MySQL.Lexer

/-!
# Parser

Recursive descent over the token list, following the operator precedence of
the MySQL 8.0 grammar (`sql_yacc.yy`):

```
expr      := expr OR expr | expr XOR expr | expr AND expr | NOT expr | bool_pri
bool_pri  := bool_pri IS [NOT] {NULL|TRUE|FALSE|UNKNOWN} | bool_pri comp_op predicate | predicate
predicate := bit_expr [NOT] IN (...) | bit_expr [NOT] BETWEEN bit_expr AND predicate
           | bit_expr [NOT] LIKE simple_expr | bit_expr
bit_expr  := | > & > << >> > + - > * / DIV % MOD > ^ > unary (- ~ ! +) > simple_expr
```

`HIGH_NOT_PRECEDENCE` moves `NOT` to the level of `!`; `PIPES_AS_CONCAT`
turns `||` into a high-precedence concatenation.  Every function carries a
fuel argument so that all definitions are structurally recursive and can be
evaluated by the kernel.
-/

namespace MySQL

inductive PErr where
  /-- Syntax error at the token starting at this offset. -/
  | at (pos : Nat)
  /-- Syntax error at end of input. -/
  | eoi
  /-- A non-syntax error raised while parsing (e.g. unsupported construct). -/
  | err (e : Err)

abbrev P := StateT (List Tok × Nat) (Except PErr)

/-! ## Reserved words (MySQL 8.0, those marked (R)) -/

def reservedWords : List Txt := [
  txt!"accessible", txt!"add", txt!"all", txt!"alter", txt!"analyze", txt!"and", txt!"as", txt!"asc",
  txt!"asensitive", txt!"before", txt!"between", txt!"bigint", txt!"binary", txt!"blob", txt!"both",
  txt!"by", txt!"call", txt!"cascade", txt!"case", txt!"change", txt!"char", txt!"character",
  txt!"check", txt!"collate", txt!"column", txt!"condition", txt!"constraint", txt!"continue",
  txt!"convert", txt!"create", txt!"cross", txt!"cube", txt!"cume_dist", txt!"current_date",
  txt!"current_time", txt!"current_timestamp", txt!"current_user", txt!"cursor", txt!"database",
  txt!"databases", txt!"day_hour", txt!"day_microsecond", txt!"day_minute", txt!"day_second",
  txt!"dec", txt!"decimal", txt!"declare", txt!"default", txt!"delayed", txt!"delete",
  txt!"dense_rank", txt!"desc", txt!"describe", txt!"deterministic", txt!"distinct",
  txt!"distinctrow", txt!"div", txt!"double", txt!"drop", txt!"dual", txt!"each", txt!"else",
  txt!"elseif", txt!"empty", txt!"enclosed", txt!"escaped", txt!"except", txt!"exists", txt!"exit",
  txt!"explain", txt!"false", txt!"fetch", txt!"first_value", txt!"float", txt!"float4",
  txt!"float8", txt!"for", txt!"force", txt!"foreign", txt!"from", txt!"fulltext", txt!"function",
  txt!"generated", txt!"get", txt!"grant", txt!"group", txt!"grouping", txt!"groups", txt!"having",
  txt!"high_priority", txt!"hour_microsecond", txt!"hour_minute", txt!"hour_second", txt!"if",
  txt!"ignore", txt!"in", txt!"index", txt!"infile", txt!"inner", txt!"inout", txt!"insensitive",
  txt!"insert", txt!"int", txt!"int1", txt!"int2", txt!"int3", txt!"int4", txt!"int8",
  txt!"integer", txt!"intersect", txt!"interval", txt!"into", txt!"io_after_gtids",
  txt!"io_before_gtids", txt!"is", txt!"iterate", txt!"join", txt!"json_table", txt!"key",
  txt!"keys", txt!"kill", txt!"lag", txt!"last_value", txt!"lateral", txt!"lead", txt!"leading",
  txt!"leave", txt!"left", txt!"like", txt!"limit", txt!"linear", txt!"lines", txt!"load",
  txt!"localtime", txt!"localtimestamp", txt!"lock", txt!"long", txt!"longblob", txt!"longtext",
  txt!"loop", txt!"low_priority", txt!"master_bind", txt!"master_ssl_verify_server_cert",
  txt!"match", txt!"maxvalue", txt!"mediumblob", txt!"mediumint", txt!"mediumtext",
  txt!"middleint", txt!"minute_microsecond", txt!"minute_second", txt!"mod", txt!"modifies",
  txt!"natural", txt!"not", txt!"no_write_to_binlog", txt!"nth_value", txt!"ntile", txt!"null",
  txt!"numeric", txt!"of", txt!"on", txt!"optimize", txt!"optimizer_costs", txt!"option",
  txt!"optionally", txt!"or", txt!"order", txt!"out", txt!"outer", txt!"outfile", txt!"over",
  txt!"partition", txt!"precision", txt!"primary", txt!"procedure", txt!"purge", txt!"range",
  txt!"rank", txt!"read", txt!"reads", txt!"read_write", txt!"real", txt!"recursive",
  txt!"references", txt!"regexp", txt!"release", txt!"rename", txt!"repeat", txt!"replace",
  txt!"require", txt!"resignal", txt!"restrict", txt!"return", txt!"revoke", txt!"right",
  txt!"rlike", txt!"row", txt!"rows", txt!"row_number", txt!"schema", txt!"schemas",
  txt!"second_microsecond", txt!"select", txt!"sensitive", txt!"separator", txt!"set", txt!"show",
  txt!"signal", txt!"smallint", txt!"spatial", txt!"specific", txt!"sql", txt!"sqlexception",
  txt!"sqlstate", txt!"sqlwarning", txt!"sql_big_result", txt!"sql_calc_found_rows",
  txt!"sql_small_result", txt!"ssl", txt!"starting", txt!"stored", txt!"straight_join",
  txt!"system", txt!"table", txt!"terminated", txt!"then", txt!"tinyblob", txt!"tinyint",
  txt!"tinytext", txt!"to", txt!"trailing", txt!"trigger", txt!"true", txt!"undo", txt!"union",
  txt!"unique", txt!"unlock", txt!"unsigned", txt!"update", txt!"usage", txt!"use", txt!"using",
  txt!"utc_date", txt!"utc_time", txt!"utc_timestamp", txt!"values", txt!"varbinary",
  txt!"varchar", txt!"varcharacter", txt!"varying", txt!"virtual", txt!"when", txt!"where",
  txt!"while", txt!"window", txt!"with", txt!"write", txt!"xor", txt!"year_month", txt!"zerofill" ]

/-- Reserved words bucketed by first letter (kernel-friendly lookup). -/
def reservedBucket (c : Nat) : List Txt :=
  reservedWords.filter (fun w => match w with | d :: _ => Nat.beq d c | [] => false)

def isReserved (low : Txt) : Bool :=
  match low with
  | [] => false
  | c :: _ => memT low (reservedBucket c)

/-! ## Token-level helpers -/

def peek : P (Option Tok) := do return (← get).1.head?
def peek2 : P (Option Tok) := do return ((← get).1.drop 1).head?
def peek3 : P (Option Tok) := do return ((← get).1.drop 2).head?
def advance : P Unit := modify fun (ts, last) => match ts with
  | [] => ([], last)
  | t :: r => (r, t.stop)

def failHere {α : Type} : P α := do
  match (← get).1 with
  | [] => throw .eoi
  | t :: _ => throw (.at t.pos)

def unsupported {α : Type} (what : String) : P α := throw (.err (Err.unsupported what))

def isKwT (k : Txt) : Option Tok → Bool
  | some ⟨.word _ l, _, _, _⟩ => teq l k
  | _ => false

def isSymT (s : Txt) : Option Tok → Bool
  | some ⟨.sym x, _, _, _⟩ => teq x s
  | _ => false

def kw? (k : Txt) : P Bool := do
  if isKwT k (← peek) then advance; return true else return false

def kw (k : Txt) : P Unit := do
  if ← kw? k then pure () else failHere

def sym? (s : Txt) : P Bool := do
  if isSymT s (← peek) then advance; return true else return false

def sym (s : Txt) : P Unit := do
  if ← sym? s then pure () else failHere

/-- An identifier: quoted, or an unquoted non-reserved word. -/
def ident : P Txt := do
  match ← peek with
  | some ⟨.qid t, _, _, _⟩ => advance; return t
  | some ⟨.word raw low, _, _, _⟩ => if isReserved low then failHere else do advance; return raw
  | _ => failHere

/-- Identifier after `.` in a qualified name: reserved words are allowed. -/
def identAfterDot : P Txt := do
  match ← peek with
  | some ⟨.qid t, _, _, _⟩ => advance; return t
  | some ⟨.word raw _, _, _, _⟩ => advance; return raw
  | _ => failHere

def isIdentTok : Option Tok → Bool
  | some ⟨.qid _, _, _, _⟩ => true
  | some ⟨.word _ l, _, _, _⟩ => !isReserved l
  | _ => false

def natLit : P Nat := do
  match ← peek with
  | some ⟨.num ip [] false none, _, _, _⟩ => advance; return digitsVal ip
  | _ => failHere

/-- Numeric literal value: exact integer, exact decimal or approximate. -/
def numValue (ip fp : Txt) (dot : Bool) (ex : Option Int) : Value :=
  match ex with
  | some e => .dbl (NumScan.toDbl ⟨false, ip, fp, e⟩)
  | none =>
    if dot then .dec (digitsVal (ip ++ fp)) fp.length
    else Value.ofNatLit (digitsVal ip)

/-- Adjacent string literals are concatenated. -/
def strConcat : Nat → Txt → P Txt
  | 0, acc => pure acc
  | f + 1, acc => do
    match ← peek with
    | some ⟨.str s, _, _, _⟩ => advance; strConcat f (acc ++ s)
    | _ => pure acc

/-- Left-associative chain `next (op next)*`. -/
def chainLeft (next : P Expr) (opOf : Option Tok → Option BinOp) : Nat → Expr → P Expr
  | 0, l => pure l
  | f + 1, l => do
    match opOf (← peek) with
    | some op => advance; let r ← next; chainLeft next opOf f (.bin op l r)
    | none => pure l

def orOp (mode : SqlMode) (t : Option Tok) : Option BinOp :=
  if isKwT txt!"or" t || (isSymT txt!"||" t && !mode.pipesAsConcat) then some .or else none
def xorOp (t : Option Tok) : Option BinOp := if isKwT txt!"xor" t then some .xor else none
def andOp (t : Option Tok) : Option BinOp :=
  if isKwT txt!"and" t || isSymT txt!"&&" t then some .and else none
def compOp (t : Option Tok) : Option BinOp :=
  match t with
  | some ⟨.sym s, _, _, _⟩ =>
    if teq s txt!"=" then some .eq
    else if teq s txt!"<=>" then some .nullEq
    else if teq s txt!"<>" || teq s txt!"!=" then some .ne
    else if teq s txt!"<" then some .lt
    else if teq s txt!"<=" then some .le
    else if teq s txt!">" then some .gt
    else if teq s txt!">=" then some .ge
    else none
  | _ => none
def bitOrOp (t : Option Tok) : Option BinOp := if isSymT txt!"|" t then some .bitOr else none
def bitAndOp (t : Option Tok) : Option BinOp := if isSymT txt!"&" t then some .bitAnd else none
def shiftOp (t : Option Tok) : Option BinOp :=
  if isSymT txt!"<<" t then some .shl else if isSymT txt!">>" t then some .shr else none
def addOp (t : Option Tok) : Option BinOp :=
  if isSymT txt!"+" t then some .add else if isSymT txt!"-" t then some .sub else none
def mulOp (t : Option Tok) : Option BinOp :=
  if isSymT txt!"*" t then some .mul
  else if isSymT txt!"/" t then some .div
  else if isSymT txt!"%" t || isKwT txt!"mod" t then some .mod
  else if isKwT txt!"div" t then some .intDiv
  else none
def bitXorOp (t : Option Tok) : Option BinOp := if isSymT txt!"^" t then some .bitXor else none

def aggKindOf (low : Txt) : Option AggKind :=
  if teq low txt!"count" then some .count
  else if teq low txt!"sum" then some .sum
  else if teq low txt!"avg" then some .avg
  else if teq low txt!"min" then some .min
  else if teq low txt!"max" then some .max
  else if teq low txt!"group_concat" then some .groupConcat
  else none

/-- Reserved words that may still be used as built-in function names. -/
def reservedFunctions : List Txt :=
  [txt!"if", txt!"left", txt!"right", txt!"replace", txt!"mod", txt!"database", txt!"repeat",
   txt!"insert", txt!"char", txt!"convert", txt!"schema"]

def startsQuery (t : Option Tok) : Bool := isKwT txt!"select" t

def pCastTy : P CastTy := do
  if ← kw? txt!"signed" then let _ ← kw? txt!"integer"; let _ ← kw? txt!"int"; return .signed
  if ← kw? txt!"unsigned" then let _ ← kw? txt!"integer"; let _ ← kw? txt!"int"; return .unsigned
  if ← kw? txt!"char" then
    if ← sym? txt!"(" then let _ ← natLit; sym txt!")"
    return .char
  if (← kw? txt!"decimal") then
    if ← sym? txt!"(" then
      let m ← natLit
      let d ← (do if ← sym? txt!"," then natLit else pure 0)
      sym txt!")"
      return .decimal m d
    return .decimal 10 0
  if (← kw? txt!"double") || (← kw? txt!"float") then return .double
  unsupported "CAST target type"

def pOrderDir : P Bool := do
  if ← kw? txt!"desc" then return false
  let _ ← kw? txt!"asc"
  return true

section
variable (mode : SqlMode) (src : Txt)

mutual

def pExpr : Nat → P Expr
  | 0 => failHere
  | n + 1 => pOr n

def pOr : Nat → P Expr
  | 0 => failHere
  | n + 1 => do let l ← pXor n; chainLeft (pXor n) (orOp mode) 100000 l

def pXor : Nat → P Expr
  | 0 => failHere
  | n + 1 => do let l ← pAnd n; chainLeft (pAnd n) xorOp 100000 l

def pAnd : Nat → P Expr
  | 0 => failHere
  | n + 1 => do let l ← pNot n; chainLeft (pNot n) andOp 100000 l

def pNot : Nat → P Expr
  | 0 => failHere
  | n + 1 => do
    if !mode.highNotPrecedence && isKwT txt!"not" (← peek) then
      advance
      return .un .not (← pNot n)
    let e ← pPred n
    pBoolPriRest n e

def pBoolPriRest : Nat → Expr → P Expr
  | 0, e => pure e
  | n + 1, e => do
    let t ← peek
    if isKwT txt!"is" t then
      advance
      let neg ← kw? txt!"not"
      if ← kw? txt!"null" then pBoolPriRest n (.isNull e neg)
      else if ← kw? txt!"unknown" then pBoolPriRest n (.isNull e neg)
      else if ← kw? txt!"true" then pBoolPriRest n (.isTruth e true neg)
      else if ← kw? txt!"false" then pBoolPriRest n (.isTruth e false neg)
      else failHere
    else
      match compOp t with
      | some op =>
        advance
        if isKwT txt!"any" (← peek) || isKwT txt!"all" (← peek) || isKwT txt!"some" (← peek) then
          unsupported "quantified comparison (ANY/ALL/SOME)"
        let r ← pPred n
        pBoolPriRest n (.bin op e r)
      | none => pure e

def pPred : Nat → P Expr
  | 0 => failHere
  | n + 1 => do
    let e ← pBitOr n
    let t2 ← peek2
    let neg ← (do
      if isKwT txt!"not" (← peek) && (isKwT txt!"in" t2 || isKwT txt!"between" t2 ||
          isKwT txt!"like" t2 || isKwT txt!"regexp" t2 || isKwT txt!"rlike" t2) then
        advance; pure true
      else pure false)
    if ← kw? txt!"in" then
      sym txt!"("
      if startsQuery (← peek) then
        let q ← pQuery n
        sym txt!")"
        return .inSub e q neg
      let xs ← pExprList n
      sym txt!")"
      return .inList e xs neg
    else if ← kw? txt!"between" then
      let lo ← pBitOr n
      kw txt!"and"
      let hi ← pPred n
      return .between e lo hi neg
    else if ← kw? txt!"like" then
      let p ← pUnary n
      if isKwT txt!"escape" (← peek) then unsupported "LIKE ... ESCAPE"
      return .like e p neg
    else if isKwT txt!"regexp" (← peek) || isKwT txt!"rlike" (← peek) then
      unsupported "REGEXP"
    else if isKwT txt!"sounds" (← peek) || isKwT txt!"member" (← peek) then
      unsupported "SOUNDS LIKE / MEMBER OF"
    else return e

def pBitOr : Nat → P Expr
  | 0 => failHere
  | n + 1 => do let l ← pBitAnd n; chainLeft (pBitAnd n) bitOrOp 100000 l

def pBitAnd : Nat → P Expr
  | 0 => failHere
  | n + 1 => do let l ← pShift n; chainLeft (pShift n) bitAndOp 100000 l

def pShift : Nat → P Expr
  | 0 => failHere
  | n + 1 => do let l ← pAdd n; chainLeft (pAdd n) shiftOp 100000 l

def pAdd : Nat → P Expr
  | 0 => failHere
  | n + 1 => do let l ← pMul n; chainLeft (pMul n) addOp 100000 l

def pMul : Nat → P Expr
  | 0 => failHere
  | n + 1 => do let l ← pBitXor n; chainLeft (pBitXor n) mulOp 100000 l

def pBitXor : Nat → P Expr
  | 0 => failHere
  | n + 1 => do let l ← pUnary n; chainLeft (pUnary n) bitXorOp 100000 l

def pUnary : Nat → P Expr
  | 0 => failHere
  | n + 1 => do
    let t ← peek
    if isSymT txt!"-" t then advance; return .un .neg (← pUnary n)
    if isSymT txt!"+" t then advance; return (← pUnary n)
    if isSymT txt!"~" t then advance; return .un .bitNot (← pUnary n)
    if isSymT txt!"!" t then advance; return .un .not (← pUnary n)
    if mode.highNotPrecedence && isKwT txt!"not" t then advance; return .un .not (← pUnary n)
    if isKwT txt!"binary" t then unsupported "BINARY operator"
    let e ← pPrimary n
    if isKwT txt!"collate" (← peek) then unsupported "COLLATE"
    if mode.pipesAsConcat then pConcatRest n e else return e

def pConcatRest : Nat → Expr → P Expr
  | 0, e => pure e
  | n + 1, e => do
    if ← sym? txt!"||" then
      let r ← pPrimary n
      pConcatRest n (.bin .concat e r)
    else pure e

def pExprList : Nat → P (List Expr)
  | 0 => failHere
  | n + 1 => do
    let e ← pExpr n
    if ← sym? txt!"," then return e :: (← pExprList n) else return [e]

def pWhens : Nat → P (List (Expr × Expr))
  | 0 => failHere
  | n + 1 => do
    if ← kw? txt!"when" then
      let c ← pExpr n
      kw txt!"then"
      let r ← pExpr n
      return (c, r) :: (← pWhens n)
    else return []

/-- Rest of a column reference after its first identifier. -/
def pColRest : Nat → Txt → P Expr
  | 0, _ => failHere
  | _ + 1, a => do
    if isSymT txt!"." (← peek) then
      advance
      let b ← identAfterDot
      if isSymT txt!"." (← peek) then
        advance
        let c ← identAfterDot
        return .col (some a) (some b) c
      return .col none (some a) b
    return .col none none a

def pFuncArgs : Nat → P (List Expr)
  | 0 => failHere
  | n + 1 => do
    if ← sym? txt!")" then return []
    let xs ← pExprList n
    sym txt!")"
    return xs

def pPrimary : Nat → P Expr
  | 0 => failHere
  | n + 1 => do
    match ← peek with
    | none => failHere
    | some t =>
      match t.k with
      | .num ip fp dot ex => advance; return .lit (numValue ip fp dot ex)
      | .str s => advance; return .lit (.str (← strConcat 10000 s))
      | .hex v => advance; return .lit (.uint v)
      | .sysvar _ name => advance; return .sysVar name
      | .uvar _ => unsupported "user variables"
      | .qid name => advance; pColRest n name
      | .sym s =>
        if teq s txt!"(" then
          advance
          if startsQuery (← peek) then
            let q ← pQuery n
            sym txt!")"
            return .subq q
          let e ← pExpr n
          if ← sym? txt!"," then
            let rest ← pExprList n
            sym txt!")"
            return .row (e :: rest)
          sym txt!")"
          return e
        else if teq s txt!"?" then unsupported "prepared statement parameters"
        else failHere
      | .word raw low =>
        if teq low txt!"null" then advance; return .lit .null
        if teq low txt!"true" then advance; return .lit (.int 1)
        if teq low txt!"false" then advance; return .lit (.int 0)
        if teq low txt!"exists" then
          advance
          sym txt!"("
          let q ← pQuery n
          sym txt!")"
          return .exists q
        if teq low txt!"case" then
          advance
          let op ← (do if isKwT txt!"when" (← peek) then pure none else some <$> pExpr n)
          let ws ← pWhens n
          if ws.isEmpty then failHere
          let els ← (do if ← kw? txt!"else" then some <$> pExpr n else pure none)
          kw txt!"end"
          return .caseE op ws els
        if teq low txt!"cast" && isSymT txt!"(" (← peek2) then
          advance; advance
          let e ← pExpr n
          kw txt!"as"
          let ty ← pCastTy
          sym txt!")"
          return .cast e ty
        if teq low txt!"default" then
          advance
          if isSymT txt!"(" (← peek) then unsupported "DEFAULT(col)"
          return .defaultKw
        if memT low [txt!"current_date", txt!"current_time", txt!"current_timestamp", txt!"localtime",
            txt!"localtimestamp", txt!"utc_date", txt!"utc_time", txt!"utc_timestamp", txt!"interval",
            txt!"current_user"] then unsupported "temporal values"
        if (memT low [txt!"date", txt!"time", txt!"timestamp"]) &&
            (match (← peek2) with | some ⟨.str _, _, _, _⟩ => true | _ => false) then
          unsupported "temporal literals"
        let t2 ← peek2
        if isSymT txt!"(" t2 then
          let spBefore := match t2 with | some tk => tk.sp | none => false
          match aggKindOf low with
          | some k =>
            if spBefore then
              -- name followed by whitespace: not the built-in aggregate (IGNORE_SPACE is off)
              advance; advance
              let args ← pFuncArgs n
              return .func raw args true
            advance; advance
            let distinct ← kw? txt!"distinct"
            if !distinct then let _ ← kw? txt!"all"
            if k == .count && isSymT txt!"*" (← peek) && !distinct then
              advance; sym txt!")"
              if isKwT txt!"over" (← peek) then unsupported "window functions"
              return .agg .count false none
            let a ← pExpr n
            if k == .count && isSymT txt!"," (← peek) then unsupported "COUNT(DISTINCT e1, e2, ...)"
            if k == .groupConcat && (isKwT txt!"order" (← peek) || isKwT txt!"separator" (← peek)) then
              unsupported "GROUP_CONCAT ORDER BY / SEPARATOR"
            sym txt!")"
            if isKwT txt!"over" (← peek) then unsupported "window functions"
            return .agg k distinct (some a)
          | none =>
            if isReserved low && !memT low reservedFunctions then failHere
            advance; advance
            let args ← pFuncArgs n
            if isKwT txt!"over" (← peek) then unsupported "window functions"
            return .func raw args spBefore
        if isReserved low then failHere
        advance
        pColRest n raw

def pSelItem : Nat → P SelItem
  | 0 => failHere
  | n + 1 => do
    let t ← peek
    if isSymT txt!"*" t then advance; return .star none
    if isIdentTok t && isSymT txt!"." (← peek2) && isSymT txt!"*" (← peek3) then
      let name ← ident
      advance; advance
      return .star (some name)
    let start := match t with | some tk => tk.pos | none => 0
    let e ← pExpr n
    let stop := (← get).2
    let text := (src.drop start).take (stop - start)
    if ← kw? txt!"as" then
      match ← peek with
      | some ⟨.str s, _, _, _⟩ => advance; return .expr e (some s) text
      | _ => return .expr e (some (← ident)) text
    match ← peek with
    | some ⟨.str s, _, _, _⟩ => advance; return .expr e (some s) text
    | t' => if isIdentTok t' then return .expr e (some (← ident)) text else return .expr e none text

def pSelItems : Nat → P (List SelItem)
  | 0 => failHere
  | n + 1 => do
    let i ← pSelItem n
    if ← sym? txt!"," then return i :: (← pSelItems n) else return [i]

def pIdentList : Nat → P (List Txt)
  | 0 => failHere
  | n + 1 => do
    let i ← ident
    if ← sym? txt!"," then return i :: (← pIdentList n) else return [i]

def pTableFactor : Nat → P TableRef
  | 0 => failHere
  | n + 1 => do
    if isSymT txt!"(" (← peek) then
      advance
      if startsQuery (← peek) then
        let q ← pQuery n
        sym txt!")"
        let _ ← kw? txt!"as"
        if isIdentTok (← peek) then return .derived q (some (← ident))
        return .derived q none
      let refs ← pTableRefs n
      sym txt!")"
      match refs with
      | [] => failHere
      | r :: rs => return rs.foldl (fun acc x => .join .cross acc x none []) r
    let a ← ident
    let (db, name) ← (do
      if ← sym? txt!"." then return (some a, ← identAfterDot) else return (none, a))
    let _ ← kw? txt!"as"
    if isIdentTok (← peek) then return .base db name (some (← ident))
    return .base db name none

def pJoinCond : Nat → Bool → P (Option Expr × List Txt)
  | 0, _ => failHere
  | n + 1, required => do
    if ← kw? txt!"on" then return (some (← pExpr n), [])
    if ← kw? txt!"using" then
      sym txt!"("
      let cs ← pIdentList n
      sym txt!")"
      return (none, cs)
    if required then failHere else return (none, [])

def pJoinRest : Nat → TableRef → P TableRef
  | 0, l => pure l
  | n + 1, l => do
    let t ← peek
    if isKwT txt!"natural" t then unsupported "NATURAL JOIN"
    if isKwT txt!"join" t || isKwT txt!"inner" t || isKwT txt!"cross" t || isKwT txt!"straight_join" t then
      let isCross := isKwT txt!"cross" t
      if isKwT txt!"inner" t || isCross then advance; kw txt!"join" else advance
      let r ← pTableFactor n
      let (on, us) ← pJoinCond n false
      let k := if on.isNone && us.isEmpty then JoinKind.cross else .inner
      pJoinRest n (.join k l r on us)
    else if isKwT txt!"left" t || isKwT txt!"right" t then
      advance
      let _ ← kw? txt!"outer"
      kw txt!"join"
      let r ← pTableFactor n
      let (on, us) ← pJoinCond n true
      pJoinRest n (.join (if isKwT txt!"left" t then .left else .right) l r on us)
    else pure l

def pTableRef : Nat → P TableRef
  | 0 => failHere
  | n + 1 => do let f ← pTableFactor n; pJoinRest n f

def pTableRefs : Nat → P (List TableRef)
  | 0 => failHere
  | n + 1 => do
    let r ← pTableRef n
    if ← sym? txt!"," then return r :: (← pTableRefs n) else return [r]

def pOrderItems : Nat → P (List (Expr × Bool))
  | 0 => failHere
  | n + 1 => do
    let e ← pExpr n
    let asc ← pOrderDir
    if ← sym? txt!"," then return (e, asc) :: (← pOrderItems n) else return [(e, asc)]

def pSelectCore : Nat → P Select
  | 0 => failHere
  | n + 1 => do
    kw txt!"select"
    let distinct ← (do if (← kw? txt!"distinct") || (← kw? txt!"distinctrow") then pure true
                       else let _ ← kw? txt!"all"; pure false)
    let _ ← kw? txt!"sql_no_cache"
    let _ ← kw? txt!"sql_calc_found_rows"
    let items ← pSelItems n
    let from_ ← (do
      if ← kw? txt!"from" then
        if ← kw? txt!"dual" then pure [] else pTableRefs n
      else pure [])
    let where_ ← (do if ← kw? txt!"where" then some <$> pExpr n else pure none)
    let groupBy ← (do
      if ← kw? txt!"group" then
        kw txt!"by"
        let g ← pExprList n
        if isKwT txt!"with" (← peek) then unsupported "WITH ROLLUP"
        pure g
      else pure [])
    let having ← (do if ← kw? txt!"having" then some <$> pExpr n else pure none)
    if isKwT txt!"window" (← peek) then unsupported "WINDOW clause"
    return .mk distinct items from_ where_ groupBy having [] none

def pQueryTerm : Nat → P Query
  | 0 => failHere
  | n + 1 => do
    if isSymT txt!"(" (← peek) && (startsQuery (← peek2) || isSymT txt!"(" (← peek2)) then
      advance
      let q ← pQuery n
      sym txt!")"
      return q
    if isKwT txt!"with" (← peek) then unsupported "WITH (common table expressions)"
    return .sel (← pSelectCore n)

def pUnionRest : Nat → Query → P (Query × Bool)
  | 0, q => pure (q, false)
  | n + 1, q => do
    if ← kw? txt!"union" then
      let all ← (do if ← kw? txt!"all" then pure true else let _ ← kw? txt!"distinct"; pure false)
      let r ← pQueryTerm n
      let (q', _) ← pUnionRest n (.union all q r [] none)
      return (q', true)
    if isKwT txt!"intersect" (← peek) || isKwT txt!"except" (← peek) then unsupported "INTERSECT/EXCEPT"
    return (q, false)

def pQuery : Nat → P Query
  | 0 => failHere
  | n + 1 => do
    let first ← pQueryTerm n
    let (q, isUnion) ← pUnionRest n first
    let ob ← (do if ← kw? txt!"order" then kw txt!"by"; pOrderItems n else pure [])
    let lim ← (do
      if ← kw? txt!"limit" then
        let a ← natLit
        if ← sym? txt!"," then let b ← natLit; pure (some (a, b))
        else if ← kw? txt!"offset" then let b ← natLit; pure (some (b, a))
        else pure (some (0, a))
      else pure none)
    if isKwT txt!"union" (← peek) then throw (.err ⟨1221, "HY000", "Incorrect usage of UNION and ORDER BY"⟩)
    if isKwT txt!"for" (← peek) || isKwT txt!"lock" (← peek) || isKwT txt!"into" (← peek) then
      unsupported "locking reads / SELECT INTO"
    if isUnion then
      match q with
      | .union all a b _ _ => return .union all a b ob lim
      | _ => return q
    else
      match q with
      | .sel (.mk d i f w g h [] none) => return .sel (.mk d i f w g h ob lim)
      | _ =>
        if ob.isEmpty && lim.isNone then return q
        else unsupported "ORDER BY/LIMIT on a parenthesized query"

end
end

/-! ## Statements -/

def fuel0 : Nat := 100000

def pIntKind (low : Txt) : Option IntKind :=
  if teq low txt!"tinyint" || teq low txt!"int1" then some .tiny
  else if teq low txt!"smallint" || teq low txt!"int2" then some .small
  else if teq low txt!"mediumint" || teq low txt!"middleint" || teq low txt!"int3" then some .medium
  else if teq low txt!"int" || teq low txt!"integer" || teq low txt!"int4" then some .int
  else if teq low txt!"bigint" || teq low txt!"int8" then some .big
  else none

/-- Accept only the default character set / collation. -/
def pCharsetOpts : Nat → P Unit
  | 0 => pure ()
  | f + 1 => do
    let t ← peek
    let csWord := isKwT txt!"charset" t || (isKwT txt!"character" t && isKwT txt!"set" (← peek2))
    if csWord then
      if isKwT txt!"character" t then advance; advance else advance
      let _ ← sym? txt!"="
      let v ← identAfterDot
      if !(ieq v txt!"utf8mb4") then unsupported "non-default character set"
      pCharsetOpts f
    else if isKwT txt!"collate" t then
      advance
      let _ ← sym? txt!"="
      let v ← identAfterDot
      if !(ieq v txt!"utf8mb4_0900_ai_ci") then unsupported "non-default collation"
      pCharsetOpts f
    else pure ()

def pColType (mode : SqlMode) : P ColType := do
  match ← peek with
  | some ⟨.word _ low, _, _, _⟩ =>
    advance
    match pIntKind low with
    | some k =>
      if ← sym? txt!"(" then let _ ← natLit; sym txt!")"
      let uns ← (do if ← kw? txt!"unsigned" then pure true else let _ ← kw? txt!"signed"; pure false)
      if isKwT txt!"zerofill" (← peek) then unsupported "ZEROFILL"
      return .int k uns
    | none =>
    if teq low txt!"bool" || teq low txt!"boolean" then return .int .tiny false
    if memT low [txt!"decimal", txt!"dec", txt!"numeric", txt!"fixed"] then
      let (m, d) ← (do
        if ← sym? txt!"(" then
          let m ← natLit
          let d ← (do if ← sym? txt!"," then natLit else pure 0)
          sym txt!")"
          pure (m, d)
        else pure (10, 0))
      if isKwT txt!"unsigned" (← peek) || isKwT txt!"zerofill" (← peek) then unsupported "DECIMAL UNSIGNED"
      let _ ← kw? txt!"signed"
      return .decimal m d
    if teq low txt!"char" || teq low txt!"character" then
      if ← kw? txt!"varying" then
        sym txt!"("; let n ← natLit; sym txt!")"
        pCharsetOpts 10
        return .varchar n
      let n ← (do if ← sym? txt!"(" then let n ← natLit; sym txt!")"; pure n else pure 1)
      pCharsetOpts 10
      return .char n
    if teq low txt!"varchar" || teq low txt!"varcharacter" then
      sym txt!"("; let n ← natLit; sym txt!")"
      pCharsetOpts 10
      return .varchar n
    if teq low txt!"text" then
      if ← sym? txt!"(" then let _ ← natLit; sym txt!")"
      pCharsetOpts 10
      return .text 65535
    if teq low txt!"tinytext" then pCharsetOpts 10; return .text 255
    if teq low txt!"mediumtext" then pCharsetOpts 10; return .text 16777215
    if teq low txt!"longtext" then pCharsetOpts 10; return .text 4294967295
    if teq low txt!"double" || teq low txt!"real" || teq low txt!"float" || teq low txt!"float8" || teq low txt!"float4" then
      if teq low txt!"double" then let _ ← kw? txt!"precision"
      if ← sym? txt!"(" then
        let _ ← natLit
        if ← sym? txt!"," then let _ ← natLit
        sym txt!")"
      if isKwT txt!"unsigned" (← peek) then unsupported "floating point UNSIGNED"
      if teq low txt!"float" || teq low txt!"float4" || (teq low txt!"real" && mode.has SqlMode.bREAL_AS_FLOAT) then
        return .float
      return .double
    unsupported "column data type"
  | _ => failHere

def pColAttrs (mode : SqlMode) (src : Txt) : Nat → ColDef → P ColDef
  | 0, c => pure c
  | f + 1, c => do
    let t ← peek
    if isKwT txt!"not" t then
      advance; kw txt!"null"
      pColAttrs mode src f { c with null := some false }
    else if isKwT txt!"null" t then
      advance
      pColAttrs mode src f { c with null := some true }
    else if isKwT txt!"default" t then
      advance
      let e ← (do
        if isSymT txt!"(" (← peek) then
          advance
          let e ← pExpr mode src fuel0
          sym txt!")"
          pure e
        else pUnary mode src fuel0)
      pColAttrs mode src f { c with default := some e }
    else if isKwT txt!"auto_increment" t then
      advance
      pColAttrs mode src f { c with autoInc := true }
    else if isKwT txt!"unique" t then
      advance
      let _ ← kw? txt!"key"
      pColAttrs mode src f { c with unique := true }
    else if isKwT txt!"primary" t then
      advance; kw txt!"key"
      pColAttrs mode src f { c with primary := true }
    else if isKwT txt!"key" t then
      advance
      pColAttrs mode src f { c with primary := true }
    else if isKwT txt!"comment" t then
      advance
      match ← peek with
      | some ⟨.str _, _, _, _⟩ => advance; pColAttrs mode src f c
      | _ => failHere
    else if isKwT txt!"collate" t || isKwT txt!"charset" t || isKwT txt!"character" t then
      pCharsetOpts 10
      pColAttrs mode src f c
    else if isKwT txt!"check" t || isKwT txt!"references" t || isKwT txt!"generated" t ||
        isKwT txt!"as" t || isKwT txt!"on" t || isKwT txt!"visible" t || isKwT txt!"invisible" t ||
        isKwT txt!"serial" t || isKwT txt!"constraint" t then
      unsupported "column attribute"
    else pure c

def pKeyParts : Nat → P (List Txt)
  | 0 => failHere
  | f + 1 => do
    let c ← ident
    if ← sym? txt!"(" then let _ ← natLit; sym txt!")"
    let _ ← pOrderDir
    if ← sym? txt!"," then return c :: (← pKeyParts f) else return [c]

def pKeySpec : P (List Txt) := do
  sym txt!"("
  let cs ← pKeyParts 1000
  sym txt!")"
  return cs

def pTableElem (mode : SqlMode) (src : Txt) : P TableElem := do
  let t ← peek
  let t ← (do
    if isKwT txt!"constraint" t then
      advance
      if !(isKwT txt!"primary" (← peek) || isKwT txt!"unique" (← peek) || isKwT txt!"foreign" (← peek)
          || isKwT txt!"check" (← peek)) then let _ ← ident
      peek
    else pure t)
  if isKwT txt!"primary" t then
    advance; kw txt!"key"
    return .primary (← pKeySpec)
  if isKwT txt!"unique" t then
    advance
    let _ ← (do if ← kw? txt!"key" then pure true else kw? txt!"index")
    let name ← (do if isIdentTok (← peek) then some <$> ident else pure none)
    return .unique name (← pKeySpec)
  if isKwT txt!"key" t || isKwT txt!"index" t then
    advance
    let name ← (do if isIdentTok (← peek) then some <$> ident else pure none)
    return .index name (← pKeySpec)
  if isKwT txt!"foreign" t || isKwT txt!"check" t || isKwT txt!"fulltext" t || isKwT txt!"spatial" t then
    unsupported "FOREIGN KEY / CHECK / FULLTEXT / SPATIAL"
  let name ← ident
  let ty ← pColType mode
  let c ← pColAttrs mode src 50 { name := name, ty := ty }
  return .col c

def pTableElems (mode : SqlMode) (src : Txt) : Nat → P (List TableElem)
  | 0 => failHere
  | f + 1 => do
    let e ← pTableElem mode src
    if ← sym? txt!"," then return e :: (← pTableElems mode src f) else return [e]

def pTableOpts : Nat → Option Txt → P (Option Txt)
  | 0, e => pure e
  | f + 1, e => do
    let _ ← sym? txt!","
    let t ← peek
    if isKwT txt!"engine" t then
      advance
      let _ ← sym? txt!"="
      let v ← identAfterDot
      pTableOpts f (some (lowerT v))
    else if isKwT txt!"default" t then
      advance
      pTableOpts f e
    else if isKwT txt!"charset" t || isKwT txt!"character" t || isKwT txt!"collate" t then
      pCharsetOpts 10
      pTableOpts f e
    else if isKwT txt!"comment" t then
      advance
      let _ ← sym? txt!"="
      match ← peek with
      | some ⟨.str _, _, _, _⟩ => advance; pTableOpts f e
      | _ => failHere
    else if t.isNone then pure e
    else unsupported "table option"

def pTableName : P (Option Txt × Txt) := do
  let a ← ident
  if ← sym? txt!"." then return (some a, ← identAfterDot)
  return (none, a)

def pTableNames : Nat → P (List (Option Txt × Txt))
  | 0 => failHere
  | f + 1 => do
    let n ← pTableName
    if ← sym? txt!"," then return n :: (← pTableNames f) else return [n]

def pRow (mode : SqlMode) (src : Txt) : P (List Expr) := do
  sym txt!"("
  if ← sym? txt!")" then return []
  let xs ← pExprList mode src fuel0
  sym txt!")"
  return xs

def pRows (mode : SqlMode) (src : Txt) : Nat → P (List (List Expr))
  | 0 => failHere
  | f + 1 => do
    let r ← pRow mode src
    if ← sym? txt!"," then return r :: (← pRows mode src f) else return [r]

def pColRef (mode : SqlMode) (src : Txt) : P Expr := do
  let a ← ident
  pColRest mode src 10 a

def pAssigns (mode : SqlMode) (src : Txt) : Nat → P (List (Expr × Expr))
  | 0 => failHere
  | f + 1 => do
    let c ← pColRef mode src
    sym txt!"="
    let e ← pExpr mode src fuel0
    if ← sym? txt!"," then return (c, e) :: (← pAssigns mode src f) else return [(c, e)]

def colName : Expr → Txt
  | .col _ _ n => n
  | _ => []

def pInsert (mode : SqlMode) (src : Txt) : P Stmt := do
  let _ ← kw? txt!"low_priority"
  let _ ← kw? txt!"delayed"
  let _ ← kw? txt!"high_priority"
  let ignore ← kw? txt!"ignore"
  let _ ← kw? txt!"into"
  let (db, tbl) ← pTableName
  if isKwT txt!"set" (← peek) then
    advance
    let asg ← pAssigns mode src 10000
    if isKwT txt!"on" (← peek) then unsupported "ON DUPLICATE KEY UPDATE"
    return .insert ignore db tbl none (.set (asg.map fun (c, e) => (colName c, e)))
  let cols ← (do
    if isSymT txt!"(" (← peek) && !startsQuery (← peek2) then
      advance
      if ← sym? txt!")" then pure (some [])
      else
        let cs ← pIdentList mode src 10000
        sym txt!")"
        pure (some cs)
    else pure none)
  let src' ← (do
    if (← kw? txt!"values") || (← kw? txt!"value") then
      if isKwT txt!"row" (← peek) then unsupported "VALUES ROW()"
      pure (InsertSrc.values (← pRows mode src 100000))
    else if startsQuery (← peek) || isSymT txt!"(" (← peek) then
      pure (InsertSrc.query (← pQuery mode src fuel0))
    else failHere)
  if isKwT txt!"on" (← peek) then unsupported "ON DUPLICATE KEY UPDATE"
  if isKwT txt!"as" (← peek) then unsupported "INSERT ... AS alias"
  return .insert ignore db tbl cols src'

def pLimitOnly : P (Option Nat) := do
  if ← kw? txt!"limit" then return some (← natLit) else return none

def pStmtCore (mode : SqlMode) (src : Txt) : P Stmt := do
  let t ← peek
  if startsQuery t || isSymT txt!"(" t then return .query (← pQuery mode src fuel0)
  if isKwT txt!"with" t then unsupported "WITH (common table expressions)"
  if isKwT txt!"insert" t then advance; return (← pInsert mode src)
  if isKwT txt!"replace" t then unsupported "REPLACE"
  if isKwT txt!"update" t then
    advance
    let _ ← kw? txt!"low_priority"
    let ignore ← kw? txt!"ignore"
    let (db, tbl) ← pTableName
    let _ ← kw? txt!"as"
    let alias ← (do if isIdentTok (← peek) then some <$> ident else pure none)
    if isSymT txt!"," (← peek) || isKwT txt!"join" (← peek) || isKwT txt!"left" (← peek) ||
        isKwT txt!"inner" (← peek) then unsupported "multiple-table UPDATE"
    kw txt!"set"
    let sets ← pAssigns mode src 10000
    let w ← (do if ← kw? txt!"where" then some <$> pExpr mode src fuel0 else pure none)
    let ob ← (do if ← kw? txt!"order" then kw txt!"by"; pOrderItems mode src fuel0 else pure [])
    let lim ← pLimitOnly
    return .update ignore db tbl alias sets w ob lim
  if isKwT txt!"delete" t then
    advance
    let _ ← kw? txt!"low_priority"
    let _ ← kw? txt!"quick"
    if isKwT txt!"ignore" (← peek) then unsupported "DELETE IGNORE"
    kw txt!"from"
    let (db, tbl) ← pTableName
    if isSymT txt!"," (← peek) || isKwT txt!"using" (← peek) then unsupported "multiple-table DELETE"
    let w ← (do if ← kw? txt!"where" then some <$> pExpr mode src fuel0 else pure none)
    let ob ← (do if ← kw? txt!"order" then kw txt!"by"; pOrderItems mode src fuel0 else pure [])
    let lim ← pLimitOnly
    return .delete db tbl w ob lim
  if isKwT txt!"create" t then
    advance
    if (← kw? txt!"database") || (← kw? txt!"schema") then
      let ine ← (do if ← kw? txt!"if" then kw txt!"not"; kw txt!"exists"; pure true else pure false)
      let name ← ident
      pCharsetOpts 10
      return .createDb name ine
    if isKwT txt!"temporary" (← peek) then unsupported "TEMPORARY tables"
    if ← kw? txt!"table" then
      let ine ← (do if ← kw? txt!"if" then kw txt!"not"; kw txt!"exists"; pure true else pure false)
      let (db, name) ← pTableName
      if isKwT txt!"like" (← peek) then unsupported "CREATE TABLE ... LIKE"
      sym txt!"("
      if startsQuery (← peek) then unsupported "CREATE TABLE ... SELECT"
      let elems ← pTableElems mode src 1000
      sym txt!")"
      let eng ← pTableOpts 20 none
      if isKwT txt!"as" (← peek) || startsQuery (← peek) then unsupported "CREATE TABLE ... SELECT"
      return .createTable db name ine elems eng
    unsupported "CREATE (other than DATABASE/TABLE)"
  if isKwT txt!"drop" t then
    advance
    if (← kw? txt!"database") || (← kw? txt!"schema") then
      let ie ← (do if ← kw? txt!"if" then kw txt!"exists"; pure true else pure false)
      return .dropDb (← ident) ie
    if isKwT txt!"temporary" (← peek) then unsupported "TEMPORARY tables"
    if ← kw? txt!"table" then
      let ie ← (do if ← kw? txt!"if" then kw txt!"exists"; pure true else pure false)
      let names ← pTableNames 1000
      let _ ← (do if ← kw? txt!"restrict" then pure true else kw? txt!"cascade")
      return .dropTable ie names
    unsupported "DROP (other than DATABASE/TABLE)"
  if isKwT txt!"use" t then advance; return .use (← ident)
  if isKwT txt!"truncate" t then
    advance
    let _ ← kw? txt!"table"
    let (db, tbl) ← pTableName
    return .truncate db tbl
  if isKwT txt!"set" t then
    advance
    if ← kw? txt!"names" then
      let _ ← identAfterDot
      pCharsetOpts 10
      return .setNames
    match ← peek with
    | some ⟨.sysvar g name, _, _, _⟩ =>
      advance
      if !((← sym? txt!"=") || (← sym? txt!":=")) then failHere
      return .setVar g name (← pExpr mode src fuel0)
    | _ =>
      let g ← (do
        if ← kw? txt!"global" then pure true
        else if (← kw? txt!"session") || (← kw? txt!"local") then pure false
        else if isKwT txt!"persist" (← peek) then unsupported "SET PERSIST"
        else pure false)
      let name ← identAfterDot
      if !((← sym? txt!"=") || (← sym? txt!":=")) then failHere
      return .setVar g (lowerT name) (← pExpr mode src fuel0)
  if isKwT txt!"start" t then advance; kw txt!"transaction"; return .begin
  if isKwT txt!"begin" t then advance; let _ ← kw? txt!"work"; return .begin
  if isKwT txt!"commit" t then advance; let _ ← kw? txt!"work"; return .commit
  if isKwT txt!"rollback" t then
    advance
    let _ ← kw? txt!"work"
    if isKwT txt!"to" (← peek) then unsupported "savepoints"
    return .rollback
  if isKwT txt!"show" t then
    advance
    if ← kw? txt!"tables" then return .showTables
    unsupported "SHOW (other than TABLES)"
  if t.isNone then failHere
  match t with
  | some ⟨.word _ low, _, _, _⟩ =>
    if memT low [txt!"alter", txt!"rename", txt!"grant", txt!"revoke", txt!"explain", txt!"describe",
        txt!"desc", txt!"call", txt!"lock", txt!"unlock", txt!"prepare", txt!"execute", txt!"load",
        txt!"handler", txt!"analyze", txt!"optimize", txt!"savepoint", txt!"release", txt!"flush",
        txt!"kill", txt!"do", txt!"values", txt!"table"] then
      unsupported "statement kind"
    else failHere
  | _ => failHere

/-- Parse a whole statement (all tokens must be consumed). -/
def parseStmt (mode : SqlMode) (src : Txt) (toks : List Tok) : Except PErr Stmt :=
  match (do
      let s ← pStmtCore mode src
      if (← get).1.isEmpty then pure s else failHere).run (toks, 0) with
  | .ok (s, _) => .ok s
  | .error e => .error e

end MySQL
