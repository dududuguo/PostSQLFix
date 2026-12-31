import MySQL.Mode
import MySQL.Error

/-!
# Values, numeric semantics and implicit conversions

* Exact values: signed/unsigned BIGINT-domain integers and `DECIMAL`
  (`dec m s` denotes `m * 10^-s`).
* Approximate values: `Dbl`, an exact dyadic rational `m * 2^e` rounded to a
  53-bit significand with round-half-to-even after every operation, i.e. an
  IEEE-754 double without infinities, NaN or subnormals.  This makes the
  MySQL rule "string vs number compares as double" decidable in the kernel.
* Strings compare under `utf8mb4_0900_ai_ci`: case-insensitive and
  `NO PAD` (trailing spaces are significant).  Case folding is modelled for
  ASCII only.
-/

namespace MySQL

/-! ## Doubles -/

structure Dbl where
  m : Int
  e : Int
deriving DecidableEq, Repr

def bitLenAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | f + 1, n, acc =>
    if Nat.beq n 0 then acc
    else if Nat.ble 18446744073709551616 n then bitLenAux f (Nat.shiftRight n 64) (acc + 64)
    else bitLenAux f (Nat.shiftRight n 1) (acc + 1)

def bitLen (n : Nat) : Nat := bitLenAux 4000 n 0

def tzAux : Nat → Nat → Nat → Nat × Nat
  | 0, n, k => (n, k)
  | f + 1, n, k => if !Nat.beq n 0 && Nat.beq (n % 2) 0 then tzAux f (n / 2) (k + 1) else (n, k)

namespace Dbl

def zero : Dbl := ⟨0, 0⟩

/-- Build `±q * 2^e` in normal form (odd significand). -/
def norm (neg : Bool) (q : Nat) (e : Int) : Dbl :=
  if Nat.beq q 0 then zero
  else
    let (q', k) := tzAux 200 q 0
    ⟨if neg then -(q' : Int) else q', e + k⟩

def scaleDiv (p q : Nat) : Int → Nat × Nat × Nat
  | .ofNat k => let n := Nat.shiftLeft p k; (n / q, n % q, q)
  | .negSucc k => let d := Nat.shiftLeft q (k + 1); (p / d, p % d, d)

/-- Round the rational `±p/q` (`q > 0`) to the nearest double, ties to even. -/
def ofRat (neg : Bool) (p q : Nat) : Dbl :=
  if Nat.beq p 0 then zero
  else
    let k0 : Int := 53 - ((bitLen p : Int) - (bitLen q : Int))
    let r0 := scaleDiv p q k0
    let (k, (qq, r, d)) := if Nat.ble 9007199254740992 r0.1 then (k0 - 1, scaleDiv p q (k0 - 1)) else (k0, r0)
    let up := Nat.blt d (2 * r) || (Nat.beq (2 * r) d && Nat.beq (qq % 2) 1)
    norm neg (if up then qq + 1 else qq) (-k)

/-- `(negative, numerator, denominator)` of the exact value. -/
def toRat (x : Dbl) : Bool × Nat × Nat :=
  match x.e with
  | .ofNat k => (decide (x.m < 0), Nat.shiftLeft x.m.natAbs k, 1)
  | .negSucc k => (decide (x.m < 0), x.m.natAbs, Nat.shiftLeft 1 (k + 1))

def ofInt (i : Int) : Dbl := ofRat (decide (i < 0)) i.natAbs 1
def ofDec (m : Int) (s : Nat) : Dbl := ofRat (decide (m < 0)) m.natAbs (10 ^ s)

/-- Signed rational as (numerator : Int, denominator : Nat). -/
def toQ (x : Dbl) : Int × Nat :=
  let (n, p, q) := x.toRat
  (if n then -(p : Int) else p, q)

def ofQ (p : Int) (q : Nat) : Dbl := ofRat (decide (p < 0)) p.natAbs q

def add (a b : Dbl) : Dbl :=
  let (p1, q1) := a.toQ; let (p2, q2) := b.toQ
  ofQ (p1 * q2 + p2 * q1) (q1 * q2)
def neg (a : Dbl) : Dbl := ⟨-a.m, a.e⟩
def sub (a b : Dbl) : Dbl := add a (neg b)
def mul (a b : Dbl) : Dbl :=
  let (p1, q1) := a.toQ; let (p2, q2) := b.toQ
  ofQ (p1 * p2) (q1 * q2)
/-- Division; the caller handles a zero divisor. -/
def div (a b : Dbl) : Dbl :=
  let (p1, q1) := a.toQ; let (p2, q2) := b.toQ
  let num := p1 * q2
  let den := p2 * q1
  ofQ (if den < 0 then -num else num) den.natAbs
/-- `fmod`: `a - trunc(a/b) * b`, exact then rounded. -/
def fmod (a b : Dbl) : Dbl :=
  let (p1, q1) := a.toQ; let (p2, q2) := b.toQ
  -- a/b = (p1*q2)/(p2*q1)
  let t := Int.tdiv (p1 * q2) (p2 * q1)
  -- a - t*b = (p1*q2 - t*p2*q1) / (q1*q2)
  ofQ (p1 * q2 - t * p2 * q1) (q1 * q2)

def isZero (a : Dbl) : Bool := a.m == 0

/-- Exact comparison: `-1`, `0`, `1`. -/
def cmp (a b : Dbl) : Int :=
  let (p1, q1) := a.toQ; let (p2, q2) := b.toQ
  let l := p1 * q2; let r := p2 * q1
  if l < r then -1 else if l == r then 0 else 1

/-- Round to an integer, half away from zero (used when storing into exact columns). -/
def roundHalfAway (a : Dbl) : Int :=
  let (p, q) := a.toQ
  let r := (p.natAbs * 2 + q) / (2 * q)
  if p < 0 then -(r : Int) else r

/-- Decimal approximation used by the renderer: least `p ≤ 17` digits that round-trip. -/
def len10 (n : Nat) : Nat := (natT n).length

def floorLog10 (a b : Nat) : Int :=
  let t0 : Int := (len10 a : Int) - (len10 b : Int)
  let ge (t : Int) : Bool := Nat.ble (b * 10 ^ t.toNat) (a * 10 ^ (-t).toNat)
  if ge t0 then t0 else t0 - 1

def roundHalfEvenDiv (p q : Nat) : Nat :=
  let d := p / q; let r := p % q
  if Nat.blt q (2 * r) || (Nat.beq (2 * r) q && Nat.beq (d % 2) 1) then d + 1 else d

def shortestAux (x : Dbl) (a b : Nat) (t : Int) : Nat → Nat → Option (Nat × Int)
  | 0, _ => none
  | f + 1, p =>
    let e : Int := t - p + 1
    let d := roundHalfEvenDiv (a * 10 ^ (-e).toNat) (b * 10 ^ e.toNat)
    let (d, e) := if Nat.beq d (10 ^ p) then (d / 10, e + 1) else (d, e)
    let back := if e < 0 then ofRat false d (10 ^ (-e).toNat) else ofRat false (d * 10 ^ e.toNat) 1
    if back == ⟨x.m.natAbs, x.e⟩ then some (d, e) else shortestAux x a b t f (p + 1)

def stripZeros : Nat → Nat → Int → Nat × Int
  | 0, d, e => (d, e)
  | f + 1, d, e => if !Nat.beq d 0 && Nat.beq (d % 10) 0 then stripZeros f (d / 10) (e + 1) else (d, e)

/-- Render like MySQL's `%g`-style shortest representation (`1e15`, `0.30000000000000004`). -/
def render (x : Dbl) : Txt :=
  if x.m == 0 then txt!"0" else
  let (_, a, b) := x.toRat
  let t := floorLog10 a b
  match shortestAux x a b t 17 1 with
  | none => txt!"?"
  | some (d, e) =>
    let (d, e) := stripZeros 40 d e
    let ds := natT d
    let n := ds.length
    let decpt : Int := n + e
    let sign := if x.m < 0 then [45] else []
    let body :=
      if decpt > 15 || decpt < -14 then
        let mant := match ds with
          | [] => []
          | [c] => [c]
          | c :: cs => c :: 46 :: cs
        mant ++ [101] ++ intT (decpt - 1)
      else if decpt ≤ 0 then txt!"0." ++ List.replicate (-decpt).toNat 48 ++ ds
      else if decpt ≥ n then ds ++ List.replicate (decpt - n).toNat 48
      else ds.take decpt.toNat ++ [46] ++ ds.drop decpt.toNat
    sign ++ body

end Dbl

/-! ## Values -/

inductive Value where
  | null
  | int (v : Int)
  | uint (v : Nat)
  | dec (m : Int) (s : Nat)
  | dbl (d : Dbl)
  | str (t : Txt)
deriving DecidableEq, Repr

namespace Value

def ofBool (b : Bool) : Value := .int (if b then 1 else 0)
def isNull : Value → Bool | .null => true | _ => false

def maxBigint : Int := 9223372036854775807
def minBigint : Int := -9223372036854775808
def maxUBigint : Nat := 18446744073709551615

/-- Type of an integer literal: BIGINT, BIGINT UNSIGNED, else DECIMAL. -/
def ofNatLit (n : Nat) : Value :=
  if Nat.ble n 9223372036854775807 then .int n
  else if Nat.ble n maxUBigint then .uint n
  else .dec n 0

def decT (m : Int) (s : Nat) : Txt :=
  let ds := natT m.natAbs
  let ds := if Nat.ble ds.length s then List.replicate (s + 1 - ds.length) 48 ++ ds else ds
  let k := ds.length - s
  (if m < 0 then [45] else []) ++ ds.take k ++ (if Nat.beq s 0 then [] else 46 :: ds.drop k)

/-- Text form, as printed by the `mysql` client and used for string conversion. -/
def render : Value → Txt
  | .null => txt!"NULL"
  | .int v => intT v
  | .uint v => natT v
  | .dec m s => decT m s
  | .dbl d => d.render
  | .str t => t

/-- String conversion (`NULL` stays `NULL`). -/
def toTxt? : Value → Option Txt
  | .null => none
  | v => some v.render

end Value

/-! ## Scanning numbers inside strings -/

structure NumScan where
  neg : Bool
  intDigits : Txt
  fracDigits : Txt
  exp : Int
deriving Repr

def scanDigits : Txt → Txt → Txt × Txt
  | [], acc => (acc.reverse, [])
  | c :: cs, acc => if isDigit c then scanDigits cs (c :: acc) else (acc.reverse, c :: cs)

/-- Longest numeric prefix after leading whitespace, and the unconsumed rest. -/
def scanNumber (t : Txt) : Option NumScan × Txt :=
  let t := trimLeft t
  let (neg, t1) := match t with
    | 45 :: r => (true, r)
    | 43 :: r => (false, r)
    | r => (false, r)
  let (ip, t2) := scanDigits t1 []
  let (fp, t3, hadDot) := match t2 with
    | 46 :: r => let (f, r') := scanDigits r []; (f, r', true)
    | r => ([], r, false)
  if ip.isEmpty && fp.isEmpty then (none, t)
  else
    let t3 := if hadDot && ip.isEmpty && fp.isEmpty then t2 else t3
    let (ex, t4) := match t3 with
      | c :: r =>
        if Nat.beq (lowerC c) 101 then
          let (eneg, r1) := match r with
            | 45 :: r' => (true, r')
            | 43 :: r' => (false, r')
            | r' => (false, r')
          let (ed, r2) := scanDigits r1 []
          if ed.isEmpty then ((0 : Int), t3)
          else ((if eneg then -(digitsVal ed : Int) else digitsVal ed), r2)
        else (0, t3)
      | [] => (0, [])
    (some ⟨neg, ip, fp, ex⟩, t4)

def NumScan.toDbl (n : NumScan) : Dbl :=
  let mant := digitsVal (n.intDigits ++ n.fracDigits)
  let e : Int := n.exp - n.fracDigits.length
  if e < 0 then Dbl.ofRat n.neg mant (10 ^ (-e).toNat) else Dbl.ofRat n.neg (mant * 10 ^ e.toNat) 1

/-- Exact decimal `(m, s)` of a scanned number. -/
def NumScan.toDec (n : NumScan) : Int × Nat :=
  let mant := digitsVal (n.intDigits ++ n.fracDigits)
  let e : Int := n.exp - n.fracDigits.length
  let m : Int := if n.neg then -(mant : Int) else mant
  if e < 0 then (m, (-e).toNat) else (m * (10 ^ e.toNat : Nat), 0)

/-! ## Decimal helpers -/

/-- `round(m * 10^-s, to)` with half away from zero, result at scale `to`. -/
def decRescale (m : Int) (s to : Nat) : Int :=
  if Nat.ble s to then m * (10 ^ (to - s) : Nat)
  else
    let q : Nat := 10 ^ (s - to)
    let r := (m.natAbs * 2 + q) / (2 * q)
    if m < 0 then -(r : Int) else r

def divRoundAway (p : Int) (q : Int) : Int :=
  let a := p.natAbs; let b := q.natAbs
  let r := (a * 2 + b) / (2 * b)
  if (p < 0) != (q < 0) then -(r : Int) else r

def decCmp (m1 : Int) (s1 : Nat) (m2 : Int) (s2 : Nat) : Int :=
  let l := m1 * (10 ^ s2 : Nat); let r := m2 * (10 ^ s1 : Nat)
  if l < r then -1 else if l == r then 0 else 1

/-! ## Collation `utf8mb4_0900_ai_ci` (ASCII case folding, NO PAD) -/

def cmpTxtCI : Txt → Txt → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs =>
    let x := lowerC a; let y := lowerC b
    if Nat.blt x y then -1 else if Nat.blt y x then 1 else cmpTxtCI as bs

/-! ## Evaluation monad -/

structure ECtx where
  mode : SqlMode
  /-- Strict data-change statement without `IGNORE`: conversion warnings become errors. -/
  escalate : Bool := false
  /-- Inside `INSERT`/`UPDATE`/`DELETE`. -/
  dml : Bool := false
  /-- Current database (for `DATABASE()` and function error messages). -/
  db : Option Txt := none

abbrev EM := ReaderT ECtx (StateT (List Warning) (Except Err))

def warnE (e : Err) : EM Unit := modify (· ++ [e.toWarning])
def noteE (e : Err) : EM Unit := modify (· ++ [⟨.note, e.code, e.msg⟩])

/-- A conversion problem: warning, or error inside a strict data-change statement. -/
def softE (e : Err) : EM Unit := do
  if (← read).escalate then throw e else warnE e

/-- Division by zero: silent unless `ERROR_FOR_DIVISION_BY_ZERO`. -/
def divZeroE : EM Unit := do
  let c ← read
  if c.mode.errorForDivByZero then
    if c.escalate then throw Err.divisionByZero else warnE Err.divisionByZero

/-! ## Conversions inside expressions -/

/-- String to double, warning `1292 Truncated incorrect DOUBLE value` on junk. -/
def strToDbl (t : Txt) : EM Dbl := do
  let (ns, rest) := scanNumber t
  let clean := (trimLeft rest).isEmpty
  match ns with
  | none => softE (Err.truncatedWrongValue txt!"DOUBLE" t); pure Dbl.zero
  | some n => (if clean then pure () else softE (Err.truncatedWrongValue txt!"DOUBLE" t)); pure n.toDbl

def strToDec (t : Txt) : EM (Int × Nat) := do
  let (ns, rest) := scanNumber t
  let clean := (trimLeft rest).isEmpty
  match ns with
  | none => softE (Err.truncatedWrongValue txt!"DECIMAL" t); pure (0, 0)
  | some n => (if clean then pure () else softE (Err.truncatedWrongValue txt!"DECIMAL" t)); pure n.toDec

def toDbl? : Value → EM (Option Dbl)
  | .null => pure none
  | .int v => pure (Dbl.ofInt v)
  | .uint v => pure (Dbl.ofInt v)
  | .dec m s => pure (Dbl.ofDec m s)
  | .dbl d => pure d
  | .str t => some <$> strToDbl t

/-- Exact-decimal view of a value (doubles are converted through their exact value, capped at scale 30). -/
def toDec? : Value → EM (Option (Int × Nat))
  | .null => pure none
  | .int v => pure (v, 0)
  | .uint v => pure ((v : Int), 0)
  | .dec m s => pure (m, s)
  | .dbl d => let (p, q) := d.toQ; pure (divRoundAway (p * (10 ^ 30 : Nat)) q, 30)
  | .str t => some <$> strToDec t

/-- SQL truth value: `none` is UNKNOWN. -/
def truth? : Value → EM (Option Bool)
  | .null => pure none
  | .int v => pure (v != 0)
  | .uint v => pure (!Nat.beq v 0)
  | .dec m _ => pure (m != 0)
  | .dbl d => pure (!d.isZero)
  | .str t => do let d ← strToDbl t; pure (!d.isZero)

def isExact : Value → Bool
  | .int _ | .uint _ | .dec _ _ => true
  | _ => false
def isIntV : Value → Bool
  | .int _ | .uint _ => true
  | _ => false
def intOf : Value → Int
  | .int v => v
  | .uint v => v
  | _ => 0

/-- Comparison following "Type Conversion in Expression Evaluation". -/
def cmpV (a b : Value) : EM (Option Int) := do
  match a, b with
  | .null, _ => pure none
  | _, .null => pure none
  | .str x, .str y => pure (some (cmpTxtCI x y))
  | _, _ =>
    if isIntV a && isIntV b then
      let x := intOf a; let y := intOf b
      pure (some (if x < y then -1 else if x == y then 0 else 1))
    else if isExact a && isExact b then
      match (← toDec? a), (← toDec? b) with
      | some (m1, s1), some (m2, s2) => pure (some (decCmp m1 s1 m2 s2))
      | _, _ => pure none
    else
      match (← toDbl? a), (← toDbl? b) with
      | some x, some y => pure (some (Dbl.cmp x y))
      | _, _ => pure none

/-- Pure comparison used for grouping, `DISTINCT` and sorting (no warnings, NULL = NULL). -/
def cmpPure (a b : Value) : Int :=
  match (cmpV a b).run { mode := ⟨0⟩ } |>.run [] with
  | .ok (some r, _) => r
  | _ =>
    match a, b with
    | .null, .null => 0
    | .null, _ => -1
    | _, .null => 1
    | _, _ => 0

def groupEq (a b : Value) : Bool := cmpPure a b == 0

def rowEq (xs ys : List Value) : Bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs, y :: ys => groupEq x y && rowEq xs ys
  | _, _ => false

/-! ## Arithmetic -/

inductive ArOp where
  | add | sub | mul
deriving DecidableEq, Repr

def inBig (unsigned : Bool) (v : Int) : Bool :=
  if unsigned then 0 ≤ v && v ≤ (Value.maxUBigint : Int) else Value.minBigint ≤ v && v ≤ Value.maxBigint

def isUnsignedV : Value → Bool | .uint _ => true | _ => false

/-- `+ - *`.  `shown` is the expression text used in error 1690. -/
def arith (op : ArOp) (a b : Value) (shown : Txt) : EM Value := do
  if a.isNull || b.isNull then return .null
  let approx := (match a with | .dbl _ | .str _ => true | _ => false) ||
                (match b with | .dbl _ | .str _ => true | _ => false)
  if approx then
    let some x ← toDbl? a | return .null
    let some y ← toDbl? b | return .null
    return .dbl (match op with | .add => x.add y | .sub => x.sub y | .mul => x.mul y)
  if isIntV a && isIntV b then
    let x := intOf a; let y := intOf b
    let mode := (← read).mode
    let uns := (isUnsignedV a || isUnsignedV b) && !(op == .sub && mode.noUnsignedSubtraction)
    let r := match op with | .add => x + y | .sub => x - y | .mul => x * y
    if inBig uns r then
      return (if uns then .uint r.toNat else .int r)
    else throw (Err.dataOutOfRange (if uns then txt!"BIGINT UNSIGNED" else txt!"BIGINT") shown)
  let some (m1, s1) ← toDec? a | return .null
  let some (m2, s2) ← toDec? b | return .null
  match op with
  | .add => let s := max s1 s2; return .dec (decRescale m1 s1 s + decRescale m2 s2 s) s
  | .sub => let s := max s1 s2; return .dec (decRescale m1 s1 s - decRescale m2 s2 s) s
  | .mul =>
    let s := s1 + s2
    if Nat.ble s 30 then return .dec (m1 * m2) s else return .dec (decRescale (m1 * m2) s 30) 30

/-- `/`: exact operands give DECIMAL with scale `scale(a) + div_precision_increment`. -/
def divide (a b : Value) : EM Value := do
  if a.isNull || b.isNull then return .null
  let approx := (match a with | .dbl _ | .str _ => true | _ => false) ||
                (match b with | .dbl _ | .str _ => true | _ => false)
  if approx then
    let some x ← toDbl? a | return .null
    let some y ← toDbl? b | return .null
    if y.isZero then divZeroE; return .null
    return .dbl (x.div y)
  let some (m1, s1) ← toDec? a | return .null
  let some (m2, s2) ← toDec? b | return .null
  if m2 == 0 then divZeroE; return .null
  let r := min (s1 + divPrecisionIncrement) 30
  -- a/b = m1*10^s2 / (m2*10^s1); mantissa at scale r
  let num := m1 * (10 ^ (s2 + r) : Nat)
  let den := m2 * (10 ^ s1 : Nat)
  return .dec (divRoundAway num den) r

/-- `DIV`: integer division, truncating toward zero. -/
def intDiv (a b : Value) (shown : Txt) : EM Value := do
  if a.isNull || b.isNull then return .null
  if isIntV a && isIntV b then
    let y := intOf b
    if y == 0 then divZeroE; return .null
    let r := Int.tdiv (intOf a) y
    let uns := isUnsignedV a || isUnsignedV b
    if inBig uns r then return (if uns then .uint r.toNat else .int r)
    else throw (Err.dataOutOfRange (if uns then txt!"BIGINT UNSIGNED" else txt!"BIGINT") shown)
  let some (m1, s1) ← toDec? a | return .null
  let some (m2, s2) ← toDec? b | return .null
  if m2 == 0 then divZeroE; return .null
  let r := Int.tdiv (m1 * (10 ^ s2 : Nat)) (m2 * (10 ^ s1 : Nat))
  if inBig false r then return .int r else throw (Err.dataOutOfRange txt!"BIGINT" shown)

/-- `%` / `MOD`: the result has the sign of the dividend. -/
def modV (a b : Value) : EM Value := do
  if a.isNull || b.isNull then return .null
  let approx := (match a with | .dbl _ | .str _ => true | _ => false) ||
                (match b with | .dbl _ | .str _ => true | _ => false)
  if approx then
    let some x ← toDbl? a | return .null
    let some y ← toDbl? b | return .null
    if y.isZero then divZeroE; return .null
    return .dbl (x.fmod y)
  if isIntV a && isIntV b then
    let y := intOf b
    if y == 0 then divZeroE; return .null
    let r := Int.tmod (intOf a) y
    return (if isUnsignedV a then .uint r.toNat else .int r)
  let some (m1, s1) ← toDec? a | return .null
  let some (m2, s2) ← toDec? b | return .null
  if m2 == 0 then divZeroE; return .null
  let s := max s1 s2
  return .dec (Int.tmod (decRescale m1 s1 s) (decRescale m2 s2 s)) s

def negate (a : Value) (shown : Txt) : EM Value := do
  match a with
  | .null => pure .null
  | .int v => if v == Value.minBigint then throw (Err.dataOutOfRange txt!"BIGINT" shown) else pure (.int (-v))
  | .uint v => if Nat.ble v 9223372036854775808 then pure (.int (-(v : Int)))
               else throw (Err.dataOutOfRange txt!"BIGINT" shown)
  | .dec m s => pure (.dec (-m) s)
  | .dbl d => pure (.dbl d.neg)
  | .str t => do let d ← strToDbl t; pure (.dbl d.neg)

/-- Unsigned 64-bit view used by bit operators. -/
def toU64 (v : Value) : EM (Option Nat) := do
  match v with
  | .null => pure none
  | .int i => pure (some (if i < 0 then (i + 18446744073709551616).toNat else i.toNat))
  | .uint u => pure (some u)
  | .dec m s => let r := decRescale m s 0; pure (some (if r < 0 then (r + 18446744073709551616).toNat % 18446744073709551616 else r.toNat % 18446744073709551616))
  | .dbl d => let r := d.roundHalfAway; pure (some (if r < 0 then (r + 18446744073709551616).toNat % 18446744073709551616 else r.toNat % 18446744073709551616))
  | .str t => do let d ← strToDbl t; let r := d.roundHalfAway; pure (some (if r < 0 then (r + 18446744073709551616).toNat % 18446744073709551616 else r.toNat % 18446744073709551616))

/-! ## LIKE (case-insensitive, `%`, `_`, escape `\`) -/

def anySuffix (f : Txt → Bool) : Txt → Bool
  | [] => f []
  | c :: cs => f (c :: cs) || anySuffix f cs

def likeM : Txt → Txt → Bool
  | [], s => s.isEmpty
  | p :: ps, s =>
    if Nat.beq p 37 then anySuffix (likeM ps) s
    else if Nat.beq p 95 then (match s with | [] => false | _ :: t => likeM ps t)
    else if Nat.beq p 92 then
      match ps with
      | [] => (match s with | [x] => Nat.beq x 92 | _ => false)
      | e :: ps' => match s with
        | [] => false
        | x :: t => Nat.beq (lowerC x) (lowerC e) && likeM ps' t
    else match s with
      | [] => false
      | x :: t => Nat.beq (lowerC x) (lowerC p) && likeM ps t

end MySQL
