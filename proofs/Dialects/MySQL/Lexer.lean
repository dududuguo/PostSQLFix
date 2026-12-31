import MySQL.Syntax

/-!
# Lexer

Implements the lexical rules of the MySQL 8.0 manual:

* comments `# ...`, `-- ...` (the second dash must be followed by whitespace
  or a control character), `/* ... */`, optimizer hints `/*+ ... */`, and
  executable comments `/*! ... */` / `/*!NNNNN ... */` whose body is lexed as
  code when `NNNNN ≤ 80028`;
* string literals in `'...'` and (unless `ANSI_QUOTES`) `"..."`, with doubled
  quotes and the backslash escape table (unless `NO_BACKSLASH_ESCAPES`);
* identifiers quoted with backticks (and `"` under `ANSI_QUOTES`), doubled
  quote escapes, unquoted identifiers that may begin with a digit;
* exact (`12`, `1.50`) and approximate (`1e3`, `1.2E-3`) numeric literals.

`lexStmt` lexes one statement, stopping after the first top-level `;`.
-/

namespace MySQL

inductive TK where
  | word (raw low : Txt)
  | qid (t : Txt)
  | str (t : Txt)
  | num (ip fp : Txt) (dot : Bool) (exp : Option Int)
  | hex (v : Nat)
  | sym (s : Txt)
  | sysvar (global : Bool) (name : Txt)
  | uvar (name : Txt)
deriving DecidableEq, Repr

structure Tok where
  k : TK
  pos : Nat
  stop : Nat
  /-- Preceded by whitespace or a comment. -/
  sp : Bool
deriving Repr

/-- The version this model claims to be, for `/*!NNNNN ... */`. -/
def versionId : Nat := 80028

def spanIdent : Txt → Nat → Txt → Txt × Txt × Nat
  | [], n, acc => (acc.reverse, [], n)
  | c :: cs, n, acc => if isIdentChar c then spanIdent cs (n + 1) (c :: acc) else (acc.reverse, c :: cs, n)

def spanDigits : Txt → Nat → Txt → Txt × Txt × Nat
  | [], n, acc => (acc.reverse, [], n)
  | c :: cs, n, acc => if isDigit c then spanDigits cs (n + 1) (c :: acc) else (acc.reverse, c :: cs, n)

def scanQuotedId (q : Nat) : Txt → Nat → Txt → Option (Txt × Txt × Nat)
  | [], _, _ => none
  | c :: cs, n, acc =>
    if Nat.beq c q then
      match cs with
      | d :: ds => if Nat.beq d q then scanQuotedId q ds (n + 2) (q :: acc) else some (acc.reverse, cs, n + 1)
      | [] => some (acc.reverse, [], n + 1)
    else scanQuotedId q cs (n + 1) (c :: acc)

/-- Meaning of `\c` inside a string literal. -/
def escChar (c : Nat) : Txt :=
  if Nat.beq c 48 then [0]
  else if Nat.beq c 98 then [8]
  else if Nat.beq c 110 then [10]
  else if Nat.beq c 114 then [13]
  else if Nat.beq c 116 then [9]
  else if Nat.beq c 90 then [26]
  else if Nat.beq c 37 then [92, 37]
  else if Nat.beq c 95 then [92, 95]
  else [c]

def scanStr (q : Nat) (bs : Bool) : Txt → Nat → Txt → Option (Txt × Txt × Nat)
  | [], _, _ => none
  | c :: cs, n, acc =>
    if bs && Nat.beq c 92 then
      match cs with
      | [] => none
      | d :: ds => scanStr q bs ds (n + 2) ((escChar d).reverse ++ acc)
    else if Nat.beq c q then
      match cs with
      | d :: ds => if Nat.beq d q then scanStr q bs ds (n + 2) (q :: acc) else some (acc.reverse, cs, n + 1)
      | [] => some (acc.reverse, [], n + 1)
    else scanStr q bs cs (n + 1) (c :: acc)

/-- Skip to the end of the line (the newline is consumed). -/
def skipLine : Txt → Nat → Txt × Nat
  | [], n => ([], n)
  | c :: cs, n => if Nat.beq c 10 then (cs, n + 1) else skipLine cs (n + 1)

/-- Skip a block comment body up to and including `*/`. -/
def skipBlock : Txt → Nat → Option (Txt × Nat)
  | [], _ => none
  | c :: cs, n =>
    if Nat.beq c 42 then
      match cs with
      | 47 :: r => some (r, n + 2)
      | _ => skipBlock cs (n + 1)
    else skipBlock cs (n + 1)

def allDigits (t : Txt) : Bool := !t.isEmpty && t.all isDigit

/-- Split `run` as `digits e digits?` if possible. -/
def splitExp : Txt → Txt → Option (Txt × Txt)
  | [], _ => none
  | c :: cs, acc =>
    if Nat.beq (lowerC c) 101 then
      if !acc.isEmpty && acc.all isDigit && cs.all isDigit then some (acc.reverse, cs) else none
    else splitExp cs (c :: acc)

/-- Optional exponent `[eE][+-]?digits` after a decimal number. -/
def lexExp (s : Txt) : Option Int × Txt × Nat :=
  match s with
  | e :: r =>
    if Nat.beq (lowerC e) 101 then
      let (neg, r1, k1) := match r with
        | 45 :: r' => (true, r', 1)
        | 43 :: r' => (false, r', 1)
        | r' => (false, r', 0)
      let (ds, r2, k2) := spanDigits r1 0 []
      if ds.isEmpty then (none, s, 0)
      else (some (if neg then -(digitsVal ds : Int) else digitsVal ds), r2, 1 + k1 + k2)
    else (none, s, 0)
  | [] => (none, s, 0)

/-- Lex a token starting with a digit: number, hex/bit literal or identifier. -/
def lexDigitStart (s : Txt) : TK × Txt × Nat :=
  let (run, rest, k) := spanIdent s 0 []
  if allDigits run then
    match rest with
    | 46 :: r =>
      let (fp, r2, k2) := spanDigits r 0 []
      let (ex, r3, k3) := lexExp r2
      (.num run fp true ex, r3, k + 1 + k2 + k3)
    | _ => (.num run [] false none, rest, k)
  else
    match run with
    | 48 :: 120 :: hs =>
      if !hs.isEmpty && hs.all isHexDigit then (.hex (hs.foldl (fun a c => a * 16 + hexVal c) 0), rest, k)
      else (.word run (lowerT run), rest, k)
    | 48 :: 98 :: bs =>
      if !bs.isEmpty && bs.all (fun c => Nat.beq c 48 || Nat.beq c 49) then
        (.hex (bs.foldl (fun a c => a * 2 + (c - 48)) 0), rest, k)
      else (.word run (lowerT run), rest, k)
    | _ =>
      match splitExp run [] with
      | some (ip, ed) =>
        if !ed.isEmpty then (.num ip [] false (some (digitsVal ed)), rest, k)
        else
          -- `1e` followed by a sign and digits
          match rest with
          | sg :: r =>
            if Nat.beq sg 43 || Nat.beq sg 45 then
              let (ds, r2, k2) := spanDigits r 0 []
              if ds.isEmpty then (.word run (lowerT run), rest, k)
              else (.num ip [] false (some (if Nat.beq sg 45 then -(digitsVal ds : Int) else digitsVal ds)), r2, k + 1 + k2)
            else (.word run (lowerT run), rest, k)
          | [] => (.word run (lowerT run), rest, k)
      | none => (.word run (lowerT run), rest, k)

/-- Multi-character operators, longest first. -/
def symbols3 : List Txt := [txt!"<=>"]
def symbols2 : List Txt := [txt!"<=", txt!">=", txt!"<>", txt!"!=", txt!"<<", txt!">>", txt!"&&", txt!"||", txt!":="]

def startsWith : Txt → Txt → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => Nat.beq a b && startsWith as bs

def isWordLike : Option Tok → Bool
  | some ⟨.word _ _, _, _, _⟩ => true
  | some ⟨.qid _, _, _, _⟩ => true
  | some ⟨.sym [41], _, _, _⟩ => true
  | _ => false

/-- Lex error: character offset where lexing failed. -/
abbrev LexResult := Except Nat (List Tok × Txt)

def lexAux (mode : SqlMode) : Nat → Txt → Nat → Bool → Bool → List Tok → LexResult
  | 0, s, _, _, _, acc => .ok (acc.reverse, s)
  | _ + 1, [], _, _, _, acc => .ok (acc.reverse, [])
  | f + 1, c :: cs, pos, sp, inVer, acc =>
    let push (k : TK) (rest : Txt) (n : Nat) : LexResult :=
      lexAux mode f rest (pos + n) false inVer (⟨k, pos, pos + n, sp⟩ :: acc)
    if isSpace c then lexAux mode f cs (pos + 1) true inVer acc
    else if Nat.beq c 59 then .ok (acc.reverse, cs)
    else if Nat.beq c 35 then
      let (r, k) := skipLine cs 0
      lexAux mode f r (pos + 1 + k) true inVer acc
    else if Nat.beq c 45 && (match cs with
        | 45 :: d :: _ => isSpaceOrCtrl d
        | [45] => true
        | _ => false) then
      let (r, k) := skipLine cs 0
      lexAux mode f r (pos + 1 + k) true inVer acc
    else if Nat.beq c 47 && (match cs with | 42 :: _ => true | _ => false) then
      match cs with
      | _ :: 33 :: r =>
        let (ds, r', k) := spanDigits r 0 []
        if Nat.ble 5 ds.length && Nat.blt versionId (digitsVal ds) then
          match skipBlock r' 0 with
          | some (r'', k') => lexAux mode f r'' (pos + 3 + k + k') true inVer acc
          | none => .error pos
        else if Nat.ble 5 ds.length then lexAux mode f r' (pos + 3 + k) true true acc
        else lexAux mode f r (pos + 3) true true acc
      | _ :: r =>
        match skipBlock r 0 with
        | some (r', k) => lexAux mode f r' (pos + 2 + k) true inVer acc
        | none => .error pos
      | [] => .error pos
    else if inVer && Nat.beq c 42 && (match cs with | 47 :: _ => true | _ => false) then
      lexAux mode f (cs.drop 1) (pos + 2) true false acc
    else if Nat.beq c 96 || (Nat.beq c 34 && mode.ansiQuotes) then
      match scanQuotedId c cs 0 [] with
      | some (t, r, k) => push (.qid t) r (k + 1)
      | none => .error pos
    else if Nat.beq c 39 || Nat.beq c 34 then
      match scanStr c (!mode.noBackslashEscapes) cs 0 [] with
      | some (t, r, k) => push (.str t) r (k + 1)
      | none => .error pos
    else if isDigit c || (Nat.beq c 46 && !isWordLike acc.head? &&
        (match cs with | d :: _ => isDigit d | [] => false)) then
      if Nat.beq c 46 then
        let (fp, r2, k2) := spanDigits cs 0 []
        let (ex, r3, k3) := lexExp r2
        push (.num [] fp true ex) r3 (1 + k2 + k3)
      else
        let (k, r, n) := lexDigitStart (c :: cs)
        push k r n
    else if isIdentChar c then
      let (run, rest, k) := spanIdent (c :: cs) 0 []
      let low := lowerT run
      -- N'..', _charset'..', X'..', B'..'
      match rest with
      | q :: r =>
        if Nat.beq q 39 && (teq low [110] || (match low with | 95 :: _ => true | _ => false)) then
          match scanStr 39 (!mode.noBackslashEscapes) r 0 [] with
          | some (t, r', k') => push (.str t) r' (k + 1 + k')
          | none => .error pos
        else if Nat.beq q 39 && (teq low [120] || teq low [98]) then
          match scanStr 39 false r 0 [] with
          | some (t, r', k') =>
            let v := if teq low [120] then t.foldl (fun a d => a * 16 + hexVal d) 0
                     else t.foldl (fun a d => a * 2 + (d - 48)) 0
            push (.hex v) r' (k + 1 + k')
          | none => .error pos
        else push (.word run low) rest k
      | [] => push (.word run low) rest k
    else if Nat.beq c 64 then
      match cs with
      | 64 :: r =>
        let (n1, r1, k1) := spanIdent r 0 []
        let l1 := lowerT n1
        match r1 with
        | 46 :: r2 =>
          if teq l1 txt!"session" || teq l1 txt!"global" || teq l1 txt!"local" then
            let (n2, r3, k2) := spanIdent r2 0 []
            push (.sysvar (teq l1 txt!"global") (lowerT n2)) r3 (2 + k1 + 1 + k2)
          else push (.sysvar false l1) r1 (2 + k1)
        | _ => push (.sysvar false l1) r1 (2 + k1)
      | r =>
        let (n1, r1, k1) := spanIdent r 0 []
        push (.uvar (lowerT n1)) r1 (1 + k1)
    else
      let s := c :: cs
      match symbols3.find? (startsWith s) with
      | some sy => push (.sym sy) (s.drop 3) 3
      | none =>
        match symbols2.find? (startsWith s) with
        | some sy => push (.sym sy) (s.drop 2) 2
        | none => push (.sym [c]) cs 1

/-- Lex one statement; returns its tokens and the text after the terminating `;`. -/
def lexStmt (mode : SqlMode) (s : Txt) : LexResult :=
  lexAux mode (s.length + 1) s 0 true false []

end MySQL
