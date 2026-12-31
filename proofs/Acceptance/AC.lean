import Std
set_option autoImplicit false

/- Declarative acceptance, independent of the checker, its diagnostic keys,
   its ledger and the proposal generator. The SQL instance is in SQLTop.lean. -/
namespace AC
variable {Q A F : Type}

structure Job (Q A : Type) where
  original : String
  root : Q
  target : A → Q
  text : Q → String
  k : Nat
  limit : Nat

/-- Reverse committed prefix, excluding the current query. No retired set. -/
structure Prefix (Q : Type) where
  earlier : List Q
  here : Q
  retries : Nat
  spent : Nat

def takeStep (s : Prefix Q) (t : Q) : Prefix Q :=
  ⟨s.here :: s.earlier,t,0,s.spent+1⟩
def miss (s : Prefix Q) : Prefix Q :=
  {s with retries := s.retries+1, spent := s.spent+1}

structure Meaning (Q A F : Type) where
  originalSqlError : Prop
  supported : Q → Prop
  present : Q → F → Prop
  source : Prefix Q → A → Prop
  frame : Q → A → Prop
  correspondence : Q → A → Prop
  observedSuccess : Prefix Q → String → Prop

def enumerates (m : Meaning Q A F) (q : Q) (xs : List F) :=
  xs.Nodup ∧ ∀ f, f ∈ xs ↔ m.present q f
def fewer (m : Meaning Q A F) (q t : Q) :=
  ∃ xs ys, enumerates m q xs ∧ enumerates m t ys ∧ ys.length < xs.length
def clean (m : Meaning Q A F) (q : Q) := ∀ f, ¬m.present q f
/-- A fault seen earlier may persist. It cannot cross an absence. -/
def continuous (m : Meaning Q A F) (s : Prefix Q) (t : Q) :=
  ∀ f, m.present t f → (∃ q ∈ s.earlier, m.present q f) → m.present s.here f

def permitted (j : Job Q A) (m : Meaning Q A F) (s : Prefix Q) (a : A) :=
  m.source s a ∧ m.supported (j.target a) ∧ m.frame s.here a ∧
  m.correspondence s.here a ∧ fewer m s.here (j.target a) ∧ continuous m s (j.target a)
def terminal (j : Job Q A) (m : Meaning Q A F) (s : Prefix Q) (t : Q) :=
  clean m t ∧ j.text t ≠ j.original ∧ m.observedSuccess (takeStep s t) (j.text t)

/-- A winning prefix is forced by the supplied order. Only a failed proposal
    may be skipped. Proposals after a successful terminal step are irrelevant. -/
def wins (j : Job Q A) (m : Meaning Q A F) (s : Prefix Q) : List A → String → Prop
  | [], _ => False
  | a::rest, sql =>
    let t := j.target a
    let legal := permitted j m s a
    let done := terminal j m s t
    s.retries < j.k ∧ s.spent < j.limit ∧
    ((legal ∧ done ∧ sql = j.text t) ∨
     (legal ∧ ¬clean m t ∧ wins j m (takeStep s t) rest sql) ∨
     (¬(legal ∧ (¬clean m t ∨ done)) ∧ wins j m (miss s) rest sql))

def Accept (j : Job Q A) (m : Meaning Q A F) (offers : List A) (sql : String) : Prop :=
  m.originalSqlError ∧ m.supported j.root ∧ ¬clean m j.root ∧
  wins j m ⟨[],j.root,0,0⟩ offers sql
end AC
