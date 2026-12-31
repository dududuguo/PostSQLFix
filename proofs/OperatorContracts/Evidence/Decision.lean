import Evidence.Binding
set_option autoImplicit false
namespace Evidence.Decision
open Suite PostSQLFix.Transport

/- Missing observation = pending. An observed none is a *definitive*
   exclusion for this fixed search. Timeouts and unavailable evidence
   must remain pending. Distinct witnesses can yield the same SQL. -/
inductive Verdict where
  | pending | exhausted | conflict | sole (sql : Tree)
  deriving DecidableEq, Repr

variable {A : Type}
abbrev Log (A : Type) := A → Option (Option Tree)
def hits (xs : List A) (f : Log A) := (xs.filterMap fun x => (f x).join).eraseDups
def decideMenu (xs : List A) (f : Log A) :=
  match hits xs f with
  | _::_::_ => Verdict.conflict
  | ys => if xs.all (fun x => (f x).isSome) then
            match ys with
            | [] => Verdict.exhausted
            | t::_ => Verdict.sole t
          else Verdict.pending
def Win (xs : List A) (f : Log A) (t : Tree) := ∃ x ∈ xs, f x = some (some t)
def Complete (xs : List A) (f : Log A) := ∀ x ∈ xs, f x ≠ none
def Refines (xs : List A) (f g : Log A) := ∀ x ∈ xs, ∀ y, f x = some y → g x = some y

structure Attempt where
  sql : Tree
  cert : Certificate
  channel : Channel
  receipt : Option ProofOfRun
def run (b : Auth.Book) (E : Environment) (id : Nat) (s : Session) (a : Attempt) :=
  Auth.gate b E id s a.sql a.cert a.channel a.receipt
def loaded (b : Auth.Book) (E : Environment) (id : Nat) (s : Session) (j : Auth.Job) :=
  match Auth.orient j.2 with
  | none => true
  | some side => (b (Auth.site E id s j.1 j.2 side)).isSome

def evaluate (b : Auth.Book) (E : Environment) (id : Nat) (s : Session) (a : Attempt) :
    Option (Option Tree) := do
  let r ← a.receipt
  guard (r.result != .timeout && r.snapshot == E.snapshot && r.executor == E.executor &&
    r.origin == s.initial && r.sql == a.sql)
  let _ ← E.analyze s.current
  let _ ← E.analyze a.sql
  let ev ← E.compile s.current a.sql
  guard ((Auth.jobs ev).all (loaded b E id s))
  return (run b E id s a).map Session.current

def observe (b : Auth.Book) (E : Environment) (id : Nat) (s : Session) (seen : Attempt → Bool) :
    Log Attempt := fun a => if seen a then evaluate b E id s a else none

structure Goals : Prop where
  image : ∀ {A} (xs : List A) f t, t ∈ hits xs f ↔ Win xs f t
  sole : ∀ {A} (xs : List A) f t, decideMenu xs f = .sole t ↔
    Complete xs f ∧ Win xs f t ∧ ∀ u, Win xs f u → u = t
  exhausted : ∀ {A} (xs : List A) f, decideMenu xs f = .exhausted ↔
    ∀ x ∈ xs, f x = some none
  conflict : ∀ {A} (xs : List A) f, decideMenu xs f = .conflict ↔
    ∃ t u, Win xs f t ∧ Win xs f u ∧ t ≠ u
  pending : ∀ {A} (xs : List A) f, decideMenu xs f = .pending ↔
    ¬ Complete xs f ∧ ∀ t u, Win xs f t → Win xs f u → t = u
  orderFree : ∀ {A} (xs ys : List A) f, (∀ x, x ∈ xs ↔ x ∈ ys) →
    decideMenu xs f = decideMenu ys f
  stable : ∀ {A} (xs : List A) f g, Refines xs f g → decideMenu xs f ≠ .pending →
    decideMenu xs g = decideMenu xs f
  earlyStop : ∀ {A} (xs ys : List A) f g, xs ⊆ ys → Refines xs f g →
    decideMenu xs f = .conflict → decideMenu ys g = .conflict
  uncertainty : ∀ {A} (xs : List A) f, decideMenu xs f = .pending →
    ∃ g h, Refines xs f g ∧ Refines xs f h ∧ Complete xs g ∧ Complete xs h ∧
      decideMenu xs g ≠ decideMenu xs h
  timeout : ∀ b E id s seen xs (a : Attempt) r, a ∈ xs → a.receipt = some r →
    r.result = .timeout → ∀ t, decideMenu xs (observe b E id s seen) ≠ .sole t
  truncated : ∀ b E id s seen xs t, decideMenu xs (observe b E id s seen) = .sole t →
    ∀ a ∈ xs, seen a = true
  evidenceNeeded : ∀ b E id s seen xs t, decideMenu xs (observe b E id s seen) = .sole t →
    ∀ a ∈ xs, ∃ ev, E.compile s.current a.sql = some ev ∧
      ∀ j ∈ Auth.jobs ev, loaded b E id s j = true
  freshness : ∀ b E id s seen xs, Complete xs (observe b E id s seen) →
    ∀ a ∈ xs, ∃ r, a.receipt = some r ∧ r.snapshot = E.snapshot ∧ r.executor = E.executor ∧
      r.origin = s.initial ∧ r.sql = a.sql ∧ r.result ≠ .timeout
  final : ∀ b E id (s : Session) seen xs t, (active s.ledger).card = 1 →
    decideMenu xs (observe b E id s seen) = .sole t →
    ∃ a ∈ xs, ∃ u, run b E id s a = some u ∧ u.current = t ∧ active u.ledger = ∅ ∧
      output E u = t ∧ ∃ r, a.receipt = some r ∧ r.sql = t ∧ r.origin = s.initial ∧
        r.snapshot = E.snapshot ∧ r.executor = E.executor ∧ (r.result = .rows ∨ r.result = .empty)
  noSilentChange : ∀ b E id s seen xs t, decideMenu xs (observe b E id s seen) = .sole t →
    t ≠ s.current
  duplicateWins : ∃ f : Log Bool, ∃ t, f true = some (some t) ∧ f false = some (some t) ∧
    decideMenu [true,false] f = .sole t
end Evidence.Decision
