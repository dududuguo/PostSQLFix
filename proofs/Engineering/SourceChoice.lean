import Std

namespace SourceChoice

-- A frame contains all protected syntax: query-block path, alias, peer,
-- predicates, aggregate calls, outputs and the rest of the statement.
structure View (α : Type) where
  frame : α
  relation : String
  endpoint : Option String
  deriving DecidableEq

structure OptionRow where
  target : String
  key : String
  columns : List String
  rows : Nat
  joined : Nat
  hits : Nat
  deriving DecidableEq

structure Context (α : Type) where
  source : View α
  reads : List String
  missing : List String
  menu : List OptionRow
  ownsAll : Bool
  prior : Bool

def eligible {α} (c : Context α) (r : OptionRow) :=
  c.ownsAll && !c.prior && !c.missing.isEmpty &&
  r.target != c.source.relation &&
  c.missing.all (fun x => c.reads.contains x) &&
  c.reads.all (fun x => r.columns.contains x) &&
  (c.source.endpoint.isNone ||
    (r.columns.contains r.key && r.joined == r.rows && 0 < r.hits && r.hits ≤ r.rows))

def render {α} (s : View α) (r : OptionRow) : View α :=
  {s with relation := r.target, endpoint := s.endpoint.map fun _ => r.key}

-- Zero represents NONE. The selector has no SQL-text argument.
def pick {α} (c : Context α) : Nat → Option (View α)
  | 0 => none
  | n+1 => do
    let r ← c.menu[n]?
    if eligible c r then some (render c.source r) else none

theorem exact {α} (c : Context α) (n : Nat) (v : View α) :
    pick c (n+1) = some v ↔ ∃ r, c.menu[n]? = some r ∧ eligible c r ∧ render c.source r = v := by
  cases h : c.menu[n]? with
  | none => simp [pick,h]
  | some r => cases g : eligible c r <;> simp [pick,h,g]

theorem protectedSyntax {α} (c : Context α) (i : Nat) (v : View α)
    (h : pick c i = some v) :
    v.frame = c.source.frame ∧ v.endpoint.isSome = c.source.endpoint.isSome := by
  cases i with
  | zero => contradiction
  | succ n =>
    obtain ⟨r,_,_,rfl⟩ := (exact c n v).mp h
    simp [render]

theorem covers {α} (c : Context α) (r : OptionRow) (h : eligible c r) :
    c.prior = false ∧ c.ownsAll ∧ c.missing ≠ [] ∧
    (∀ x ∈ c.reads, x ∈ r.columns) ∧ (∀ x ∈ c.missing, x ∈ r.columns) := by
  simp [eligible, List.all_eq_true, and_assoc] at h
  obtain ⟨a,b,d,_,m,s,_⟩ := h
  exact ⟨b,a,d,s,fun x hx => s x (m x hx)⟩

theorem peerBound {α} (c : Context α) (r : OptionRow) (h : eligible c r)
    (j : c.source.endpoint.isSome) : r.joined = r.rows ∧ 0 < r.hits ∧ r.hits ≤ r.rows := by
  cases e : c.source.endpoint with
  | none => simp [e] at j
  | some k =>
    simp [eligible,e,and_assoc] at h
    exact h.2.2.2.2.2.2.2

structure Receipt where
  current : Bool
  confirmed1054 : Bool
  budget : Bool
  clean : Bool
  ledger : Bool
  executed : Bool

def commit {α} [DecidableEq α] (c : Context α) (i : Nat) (v : View α) (s : Receipt) :=
  s.current && s.confirmed1054 && s.budget && s.clean && s.ledger && s.executed &&
  decide (pick c i = some v)

theorem acceptance {α} [DecidableEq α] (c : Context α) (i : Nat) (v : View α) (s : Receipt) :
    commit c i v s ↔ s.current ∧ s.confirmed1054 ∧ s.budget ∧ s.clean ∧ s.ledger ∧
    s.executed ∧ pick c i = some v := by simp [commit,and_assoc]

theorem decline {α} [DecidableEq α] (c : Context α) (v : View α) (s : Receipt) :
    commit c 0 v s = false := by simp [commit,pick]

#print axioms exact
#print axioms protectedSyntax
#print axioms covers
#print axioms peerBound
#print axioms acceptance
#print axioms decline
end SourceChoice
