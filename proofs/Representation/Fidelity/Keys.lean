import FrontierLab.Targets
set_option autoImplicit false
namespace Fidelity.Keys
open Suite PostSQLFix.Transport FrontierLab Recovery
/-- One observed lexer token. raw includes delimiters, not inter-token space. -/
abbrev Token := Nat × String
inductive Lex where
  | tokens (xs : List Token)
  | fallback (stripped : String)
  deriving DecidableEq, Repr
inductive Edit where
  | parsed (tree : Tree)
  | fallback (text : String)
  deriving DecidableEq
structure SQL where
  text : String
  lex : Lex
  tree : Tree
  edit : Edit
  deriving DecidableEq
structure Codec where
  state : Lex → Nat
  edit : Edit → Nat
def Faithful (c : Codec) := Function.Injective c.state ∧ Function.Injective c.edit
def edge (c : Codec) (s t : SQL) := (c.state s.lex,c.edit t.edit)
def Agree (c : Codec) (k : Replay.Keys) (xs : List SQL) :=
  ∀ s ∈ xs, k.state s.tree = c.state s.lex ∧ k.edit s.tree = c.edit s.edit
def Factors (xs : List SQL) :=
  ∀ s ∈ xs, ∀ t ∈ xs, s.tree = t.tree → s.lex = t.lex ∧ s.edit = t.edit
def byTree (xs : List SQL) (f : SQL → Nat) (t : Tree) :=
  ((xs.find? fun q => q.tree == t).map f).getD 0
def compile (c : Codec) (xs : List SQL) : Replay.Keys :=
  ⟨byTree xs (fun x => c.state x.lex),byTree xs (fun x => c.edit x.edit)⟩
def bare : SQL := ⟨"SELECT id FROM t",.tokens [(0,"SELECT"),(1,"id"),(2,"FROM"),(1,"t")],
  Diamond.q0,.parsed Diamond.q0⟩
def quoted : SQL := {bare with text := "SELECT `id` FROM t",   lex := .tokens [(0,"SELECT"),(3,"`id`"),(2,"FROM"),(1,"t")]}
def localId (xs : List SQL) (s : SQL) := (xs.map SQL.lex).idxOf s.lex

structure Goals : Prop where
  edgeEq : ∀ c, Faithful c → ∀ s t u v, edge c s t = edge c u v ↔ s.lex = u.lex ∧ t.edit = v.edit
  lookup : ∀ xs f s, s ∈ xs → (∀ t ∈ xs, t.tree = s.tree → f t = f s) →
    byTree xs f s.tree = f s
  construct : ∀ xs c, Factors xs → Agree c (compile c xs) xs
  necessary : ∀ xs c k, Faithful c → Agree c k xs → Factors xs
  iffExists : ∀ xs c, Faithful c → ((∃ k, Agree c k xs) ↔ Factors xs)
  unique : ∀ xs c k l, Agree c k xs → Agree c l xs → ∀ s ∈ xs,
    k.state s.tree = l.state s.tree ∧ k.edit s.tree = l.edit s.tree
  restrict : ∀ xs ys, xs ⊆ ys → Factors ys → Factors xs
  union : ∀ xs ys, Factors xs → Factors ys →
    (Factors (xs ++ ys) ↔ ∀ s ∈ xs, ∀ t ∈ ys, s.tree = t.tree → s.lex = t.lex ∧ s.edit = t.edit)
  projection : ∀ xs c k, Agree c k xs → ∀ s ∈ xs, ∀ t ∈ xs,
    (k.state s.tree,k.edit t.tree) = edge c s t
  finite : ∀ xs s t, s ∈ xs → t ∈ xs → (localId xs s = localId xs t ↔ s.lex = t.lex)
  stable : ∀ xs ys s, s ∈ xs → localId (xs ++ ys) s = localId xs s
  counter : bare.lex ≠ quoted.lex ∧ bare.edit = quoted.edit ∧ ¬ Factors [bare,quoted]
  unavoidable : ∀ k : Tree → Nat, ¬ (k bare.tree = localId [bare,quoted] bare ∧
    k quoted.tree = localId [bare,quoted] quoted)
  chargeCollision : ∀ k : Tree → Nat, ∃ l : Limits,
    Meter.Fits l [localId [bare,quoted] bare] [localId [bare,quoted] quoted] ∧
    ¬ Meter.Fits l [k bare.tree] [k quoted.tree]
#guard bare.lex != quoted.lex && bare.edit == quoted.edit
end Fidelity.Keys
