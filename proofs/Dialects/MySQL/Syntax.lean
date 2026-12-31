import MySQL.Value

/-!
# Abstract syntax of the modelled MySQL fragment
-/

namespace MySQL

inductive BinOp where
  | add | sub | mul | div | intDiv | mod
  | eq | nullEq | ne | lt | le | gt | ge
  | and | or | xor
  | bitAnd | bitOr | bitXor | shl | shr
  /-- `||` under `PIPES_AS_CONCAT`. -/
  | concat
deriving DecidableEq, Repr

inductive UnOp where
  | neg | not | bitNot | plus
deriving DecidableEq, Repr

inductive AggKind where
  | count | sum | avg | min | max | groupConcat
deriving DecidableEq, Repr

inductive CastTy where
  | signed | unsigned | char | decimal (m d : Nat) | double
deriving DecidableEq, Repr

inductive JoinKind where
  | inner | left | right | cross
deriving DecidableEq, Repr

mutual
inductive Expr where
  | lit (v : Value)
  | col (db : Option Txt) (tbl : Option Txt) (name : Txt)
  | bin (op : BinOp) (a b : Expr)
  | un (op : UnOp) (a : Expr)
  | isNull (a : Expr) (neg : Bool)
  | isTruth (a : Expr) (v : Bool) (neg : Bool)
  | between (a lo hi : Expr) (neg : Bool)
  | inList (a : Expr) (xs : List Expr) (neg : Bool)
  | like (a p : Expr) (neg : Bool)
  /-- Function call; `sp` records whitespace between the name and `(`. -/
  | func (name : Txt) (args : List Expr) (sp : Bool)
  | agg (k : AggKind) (distinct : Bool) (arg : Option Expr)
  | caseE (op : Option Expr) (whens : List (Expr × Expr)) (els : Option Expr)
  | cast (a : Expr) (t : CastTy)
  | sysVar (name : Txt)
  | defaultKw
  | row (xs : List Expr)
  | subq (q : Query)
  | exists (q : Query)
  | inSub (a : Expr) (q : Query) (neg : Bool)

inductive SelItem where
  | star (tbl : Option Txt)
  | expr (e : Expr) (alias : Option Txt) (text : Txt)

inductive TableRef where
  | base (db : Option Txt) (name : Txt) (alias : Option Txt)
  | derived (q : Query) (alias : Option Txt)
  | join (k : JoinKind) (l r : TableRef) (on : Option Expr) (usingCols : List Txt)

inductive Select where
  | mk (distinct : Bool) (items : List SelItem) (from_ : List TableRef) (where_ : Option Expr)
       (groupBy : List Expr) (having : Option Expr) (orderBy : List (Expr × Bool))
       (limit : Option (Nat × Nat))

inductive Query where
  | sel (s : Select)
  | union (all : Bool) (a b : Query) (orderBy : List (Expr × Bool)) (limit : Option (Nat × Nat))
end

instance : Inhabited Expr := ⟨.lit .null⟩
instance : Inhabited Query := ⟨.sel (.mk false [] [] none [] none [] none)⟩

namespace Select
def distinct : Select → Bool | .mk d .. => d
def items : Select → List SelItem | .mk _ i .. => i
def from_ : Select → List TableRef | .mk _ _ f .. => f
def where_ : Select → Option Expr | .mk _ _ _ w .. => w
def groupBy : Select → List Expr | .mk _ _ _ _ g .. => g
def having : Select → Option Expr | .mk _ _ _ _ _ h .. => h
def orderBy : Select → List (Expr × Bool) | .mk _ _ _ _ _ _ o _ => o
def limit : Select → Option (Nat × Nat) | .mk _ _ _ _ _ _ _ l => l
end Select

/-! ## Column types and DDL -/

inductive IntKind where
  | tiny | small | medium | int | big
deriving DecidableEq, Repr

inductive ColType where
  | int (k : IntKind) (unsigned : Bool)
  | decimal (m d : Nat)
  | char (n : Nat)
  | varchar (n : Nat)
  /-- `TINYTEXT`/`TEXT`/`MEDIUMTEXT`/`LONGTEXT` with their byte limit. -/
  | text (maxBytes : Nat)
  | double
  | float
deriving DecidableEq, Repr

structure ColDef where
  name : Txt
  ty : ColType
  /-- `some true` = explicit `NULL`, `some false` = `NOT NULL`. -/
  null : Option Bool := none
  default : Option Expr := none
  autoInc : Bool := false
  unique : Bool := false
  primary : Bool := false

inductive TableElem where
  | col (c : ColDef)
  | primary (cols : List Txt)
  | unique (name : Option Txt) (cols : List Txt)
  | index (name : Option Txt) (cols : List Txt)

inductive InsertSrc where
  | values (rows : List (List Expr))
  | set (assigns : List (Txt × Expr))
  | query (q : Query)

inductive Stmt where
  | query (q : Query)
  | createDb (name : Txt) (ifNotExists : Bool)
  | dropDb (name : Txt) (ifExists : Bool)
  | use (name : Txt)
  | createTable (db : Option Txt) (name : Txt) (ifNotExists : Bool) (elems : List TableElem)
      (engine : Option Txt)
  | dropTable (ifExists : Bool) (names : List (Option Txt × Txt))
  | insert (ignore : Bool) (db : Option Txt) (tbl : Txt) (cols : Option (List Txt)) (src : InsertSrc)
  | update (ignore : Bool) (db : Option Txt) (tbl : Txt) (alias : Option Txt)
      (sets : List (Expr × Expr)) (where_ : Option Expr) (orderBy : List (Expr × Bool))
      (limit : Option Nat)
  | delete (db : Option Txt) (tbl : Txt) (where_ : Option Expr) (orderBy : List (Expr × Bool))
      (limit : Option Nat)
  | truncate (db : Option Txt) (tbl : Txt)
  /-- `SET [SESSION|GLOBAL] var = expr`. -/
  | setVar (global : Bool) (name : Txt) (value : Expr)
  | setNames
  | begin | commit | rollback
  | showTables

end MySQL
