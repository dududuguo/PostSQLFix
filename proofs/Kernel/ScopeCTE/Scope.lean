import PostSQLFix.Kernel

/-! Qualified references in a stack of visible query blocks, nearest first.
Names are normalized. Each source occurrence has its own stable role.
The caller supplies only scopes visible at the use site. -/
set_option autoImplicit false
namespace PostSQLFix.ScopeCTE.Scope

structure Source where
  role : Nat
  columns : List String
  deriving DecidableEq, Repr

abbrev Block := List (String × Source)
abbrev Context := List Block

inductive Result where
  | absent
  | duplicateAlias
  | missing (role : Nat)
  | ambiguous (role : Nat)
  | bound (role : Nat) (column : String)
  deriving DecidableEq, Repr

def hits (b : Block) (a : String) := b.filter fun p => p.1 == a

def lookupColumn (s : Source) (c : String) : Result :=
  match s.columns.count c with
  | 0 => .missing s.role
  | 1 => .bound s.role c
  | _ => .ambiguous s.role

def resolve (a c : String) : Context → Result
  | [] => .absent
  | b :: bs =>
    match hits b a with
    | [] => resolve a c bs
    | [(_,s)] => lookupColumn s c
    | _ => .duplicateAlias

def Silent (xs : Context) (a : String) : Prop :=
  ∀ b ∈ xs, ∀ p ∈ b, p.1 ≠ a

/-- A successful lookup has a nearest unique binder and a unique export. -/
def ExactResolution : Prop := ∀ xs a c i,
  resolve a c xs = .bound i c ↔
    ∃ inner b outer s, xs = inner ++ b :: outer ∧ Silent inner a ∧
      hits b a = [(a,s)] ∧ s.role = i ∧ s.columns.count c = 1

def Shadowing : Prop := ∀ inner b outer other a c,
  hits b a ≠ [] →
  resolve a c (inner ++ b :: outer) = resolve a c (inner ++ b :: other)

/-- The declaration being renamed is singled out in its block. A closer
binder shadows it even when that closer binder lacks the requested column. -/
def renameUse (inner : Context) (old newName a : String) : String :=
  if a == old && inner.all (fun b => (hits b old).isEmpty) then newName else a

def Alpha : Prop := ∀ (inner : Context) (siblings : Block) (outer : Context)
    (s : Source) (old newName a c : String),
  old ≠ newName → a ≠ newName → Silent [siblings] old →
  Silent (inner ++ siblings :: outer) newName →
  resolve (renameUse inner old newName a) c
    (inner ++ ((newName,s) :: siblings) :: outer) =
  resolve a c (inner ++ ((old,s) :: siblings) :: outer)

def Locality : Prop := ∀ inner outer a c,
  Silent inner a → resolve a c (inner ++ outer) = resolve a c outer

def orders : Block := [("o",⟨1,["id","acct_id"]⟩)]
def localO : Block := [("o",⟨2,["id"]⟩)]
def capture : Block := [("z",⟨3,["id"]⟩)]

def Examples : Prop :=
  resolve "o" "acct_id" [localO,orders] = .missing 2 ∧
  resolve "o" "id" [orders ++ localO] = .duplicateAlias ∧
  resolve "o" "id" [[("o",⟨1,["id","id"]⟩)],orders] = .ambiguous 1 ∧
  renameUse [localO] "o" "z" "o" = "o" ∧
  resolve "o" "id" [capture,orders] = .bound 1 "id" ∧
  resolve "z" "id" [capture,[("z",⟨1,["id","acct_id"]⟩)]] = .bound 3 "id"

def Targets : Prop := ExactResolution ∧ Shadowing ∧ Alpha ∧ Locality ∧ Examples
end PostSQLFix.ScopeCTE.Scope
