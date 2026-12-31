import Bridge.Checker
set_option autoImplicit false
namespace Bridge

/-- Independent pointwise specification. Indices, not membership alone,
    distinguish repeated occurrences, parallel joins, and swapped operands. -/
def Across {α β : Type} (xs : List α) (ys : List β) (R : Nat → α → β → Prop) : Prop :=
  xs.length = ys.length ∧
  ∀ i x y, xs[i]? = some x → ys[i]? = some y → R i x y

def Shape (q t : Query) : Prop :=
  q.root = t.root ∧ q.distinct = t.distinct ∧
  Across q.joins t.joins (fun _ a b =>
    a.src = b.src ∧ a.kind = b.kind ∧ a.terms.length = b.terms.length) ∧
  Across q.items t.items (fun _ a b => a.op = b.op ∧ a.label = b.label) ∧
  Across q.filters t.filters (fun _ a b =>
    a.op = b.op ∧ a.literal = b.literal ∧ a.quoted = b.quoted) ∧
  q.groups.length = t.groups.length

def Visible (ss : List Source) (a : String) : Prop := ∃ s ∈ ss, s.role = a
def Bound (db : Catalog) (ss : List Source) (r : Ref) : Prop :=
  ∃ s ∈ ss, s.role = r.role ∧ ∃ t ∈ db, t.table = s.table ∧ r.col ∈ t.columns

def VisibleAt (q : Query) : Prop :=
  ∀ i j, q.joins[i]? = some j → ∀ e ∈ j.terms, ∀ r ∈ [e.lhs,e.rhs],
    Visible (sources q) r.role → Visible (scopeAt q i) r.role

/-- Reverse search represents the last target written by _binding_targets. -/
def Authorized (gs : Grants) (r t : Ref) : Prop :=
  r = t ∨ ∃ g, grant gs r = some g ∧
    ((g.keep = true ∧ (r.role = t.role ∨ (r.col = t.col ∧ t.role ∈ g.owners))) ∨
     (g.keep = false ∧ (g.qualify = true → r.col = t.col) ∧
       (g.owners ≠ [] → t.role ∈ g.owners ∧ r.col = t.col)))

def Occurs (q t : Query) (r s : Ref) : Prop :=
  ∃ i : Nat, (refs q)[i]? = some r ∧ (refs t)[i]? = some s
def Uniform (q t : Query) : Prop :=
  ∀ a b c, Occurs q t a b → Occurs q t a c → b = c

def Legacy (gs : Grants) (q t : Query) : Prop :=
  Shape q t ∧ Uniform q t ∧
  (∀ r s, Occurs q t r s → Authorized gs r s) ∧
  ∀ r, (loops t).count r ≤ (loops q).count r

def EdgeRel (ss : List Source) (introduced : String) (a b : Edge) : Prop :=
  a = b ∨
    (Visible ss b.lhs.role ∧ Visible ss b.rhs.role ∧
     (Visible ss a.lhs.role → a.lhs.role = b.lhs.role) ∧
     (Visible ss a.rhs.role → a.rhs.role = b.rhs.role) ∧
     b.lhs.role ≠ b.rhs.role ∧ (b.lhs.role = introduced ∨ b.rhs.role = introduced))

def JoinRel (q t : Query) : Prop :=
  Across q.joins t.joins (fun i a b =>
    Across a.terms b.terms (fun _ x y => EdgeRel (scopeAt q i) a.src.role x y))

def Admissible (db : Catalog) (gs : Grants) (q t : Query) : Prop :=
  Legacy gs q t ∧ wellFormed db q ∧ VisibleAt q ∧ VisibleAt t ∧ JoinRel q t ∧
  ∀ r s, Occurs q t r s → r ≠ s → ¬ Bound db (sources q) r ∧ Bound db (sources q) s

def Connects (e : Edge) (a b : String) : Prop :=
  e.lhs.role = a ∧ e.rhs.role = b ∧ a ≠ b

def Public (p : Publication) (r : Receipt) : Prop :=
  p.initialFailure ∧ p.requested ≠ p.original ∧
  r.initial = p.original ∧ r.sql = p.requested ∧
  r.executor = p.executor ∧ p.loopExecutor = p.executor ∧
  p.firstSql = p.original ∧ p.lastSql = p.requested ∧
  p.active = [] ∧ (r.result = .empty ∨ r.result = .rows)

end Bridge
