import Lean

/-!
# Text as lists of code points

The Lean kernel evaluates `String.toList` very slowly (strings are UTF-8
byte arrays), so the whole model works on `Txt := List Nat`, a list of
Unicode scalar values.  Literal text in the model and in the test suite is
written with the elaborator `txt!"..."`, which expands at elaboration time
into a list of raw natural-number literals.  Kernel reduction then only ever
touches `Nat`, whose arithmetic and comparisons are GMP-accelerated.
-/

namespace MySQL

/-- Text: a list of Unicode code points. -/
abbrev Txt := List Nat

/-- `txt!"abc"` elaborates to `[97, 98, 99] : List Nat` using raw literals. -/
syntax:max (name := txtLit) "txt!" str : term

open Lean Elab Term Meta in
elab_rules : term
  | `(txt! $s:str) => do
    let cs := s.getString.toList
    mkListLit (mkConst ``Nat) (cs.map fun c => mkRawNatLit c.toNat)

/-! ## Character classes (ASCII-oriented, as in MySQL's lexer) -/

@[inline] def isDigit (c : Nat) : Bool := Nat.ble 48 c && Nat.ble c 57
@[inline] def isUpperA (c : Nat) : Bool := Nat.ble 65 c && Nat.ble c 90
@[inline] def isLowerA (c : Nat) : Bool := Nat.ble 97 c && Nat.ble c 122
@[inline] def isAlpha (c : Nat) : Bool := isUpperA c || isLowerA c
@[inline] def isHexDigit (c : Nat) : Bool :=
  isDigit c || (Nat.ble 65 c && Nat.ble c 70) || (Nat.ble 97 c && Nat.ble c 102)
/-- Characters permitted in unquoted identifiers: `[0-9a-zA-Z$_]` and U+0080 .. U+FFFF. -/
@[inline] def isIdentChar (c : Nat) : Bool :=
  isAlpha c || isDigit c || Nat.beq c 95 || Nat.beq c 36 || (Nat.ble 128 c && Nat.ble c 65535)
@[inline] def isSpace (c : Nat) : Bool :=
  Nat.beq c 32 || Nat.beq c 9 || Nat.beq c 10 || Nat.beq c 13 || Nat.beq c 11 || Nat.beq c 12
/-- Whitespace or control character (used by the `-- ` comment rule). -/
@[inline] def isSpaceOrCtrl (c : Nat) : Bool := Nat.ble c 32

@[inline] def lowerC (c : Nat) : Nat := if isUpperA c then c + 32 else c
@[inline] def upperC (c : Nat) : Nat := if isLowerA c then c - 32 else c

def lowerT (t : Txt) : Txt := t.map lowerC
def upperT (t : Txt) : Txt := t.map upperC

/-- Exact equality of texts. -/
def teq : Txt → Txt → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && teq as bs
  | _, _ => false

/-- ASCII case-insensitive equality. -/
def ieq : Txt → Txt → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq (lowerC a) (lowerC b) && ieq as bs
  | _, _ => false

/-- `memI x xs`: `x` occurs in `xs` up to ASCII case. -/
def memI (x : Txt) : List Txt → Bool
  | [] => false
  | y :: ys => ieq x y || memI x ys

def memT (x : Txt) : List Txt → Bool
  | [] => false
  | y :: ys => teq x y || memT x ys

/-! ## Numbers to text -/

def natDigits : Nat → Nat → Txt → Txt
  | 0, _, acc => acc
  | f + 1, n, acc =>
    let acc := (48 + n % 10) :: acc
    if Nat.blt n 10 then acc else natDigits f (n / 10) acc

/-- Decimal representation of a natural number (up to 400 digits). -/
def natT (n : Nat) : Txt := natDigits 400 n []

def intT : Int → Txt
  | .ofNat n => natT n
  | .negSucc n => 45 :: natT (n + 1)

/-- Value of a list of decimal digit characters. -/
def digitsVal (l : Txt) : Nat := l.foldl (fun acc c => acc * 10 + (c - 48)) 0

def hexVal (c : Nat) : Nat :=
  if isDigit c then c - 48 else if Nat.ble 97 (lowerC c) then lowerC c - 87 else 0

/-! ## Conversions with `String` (used only by the executable and messages) -/

def Txt.toString (t : Txt) : String := String.ofList (t.map Char.ofNat)
def ofString (s : String) : Txt := s.toList.map Char.toNat

instance : ToString Txt := ⟨fun t => Txt.toString t⟩

/-! ## Small list utilities (all structurally recursive, kernel friendly) -/

def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => nth? as n

def findIdx? {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | a :: as => if p a then some 0 else (findIdx? p as).map (· + 1)

/-- Stable insertion into a sorted list (`le a b` means `a` may precede `b`). -/
def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le y x then y :: insertBy le x ys else x :: y :: ys

/-- Stable insertion sort. -/
def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

/-- Remove later duplicates according to `eq` (keeps first occurrences). -/
def dedupBy {α : Type} (eq : α → α → Bool) : List α → List α → List α
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.any (eq x) then dedupBy eq xs acc else dedupBy eq xs (x :: acc)

def joinT (sep : Txt) : List Txt → Txt
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep ++ joinT sep xs

/-- Split on a separator character. -/
def splitOn (sep : Nat) : Txt → Txt → List Txt
  | [], cur => [cur.reverse]
  | c :: cs, cur => if Nat.beq c sep then cur.reverse :: splitOn sep cs [] else splitOn sep cs (c :: cur)

def trimLeft : Txt → Txt
  | [] => []
  | c :: cs => if isSpace c then trimLeft cs else c :: cs

def trimT (t : Txt) : Txt := (trimLeft (trimLeft t).reverse).reverse

/-- Remove trailing spaces (U+0020 only), as done when retrieving `CHAR` values. -/
def rtrimSpaces (t : Txt) : Txt :=
  let rec go : Txt → Txt
    | [] => []
    | c :: cs => if Nat.beq c 32 then go cs else c :: cs
  (go t.reverse).reverse

def allSpaces (t : Txt) : Bool := t.all (fun c => Nat.beq c 32)

end MySQL
