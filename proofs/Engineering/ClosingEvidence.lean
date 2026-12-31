/- A previously authorized lookup may coexist with a freshly validated set
   of outer diagnostics. Only the reanalyzed binding supplies grouping sites.
   SQL parsing, AST comparison, role identity and the monitor are external. -/
namespace ClosingEvidence

structure Evidence where
  active : List Nat
  fresh : List Nat
  bindingMenu : List Nat
  sitesAfter : Nat → List Nat
  code : Nat
  outerOnly : Bool

def permitted (e : Evidence) (plan : Nat) (sites : List Nat) : Prop :=
  e.outerOnly = true ∧ e.code = 1054 ∧ e.active.Perm e.fresh ∧
  plan ∈ e.bindingMenu ∧ sites ≠ [] ∧ sites = e.sitesAfter plan

theorem no_new_grant {e : Evidence} {p : Nat} {s : List Nat}
    (h : permitted e p s) : p ∈ e.bindingMenu ∧ s = e.sitesAfter p :=
  ⟨h.2.2.2.1, h.2.2.2.2.2⟩

theorem stale_blocked {e : Evidence} {p : Nat} {s : List Nat}
    (h : ¬e.active.Perm e.fresh) : ¬permitted e p s :=
  fun hp => h hp.2.2.1

theorem wrong_code {e : Evidence} {p : Nat} {s : List Nat}
    (h : e.code ≠ 1054) : ¬permitted e p s :=
  fun hp => h hp.2.1

theorem order_independent {e : Evidence} {p : Nat} {s xs : List Nat}
    (h : xs.Perm e.active) :
    permitted {e with active := xs} p s ↔ permitted e p s := by
  have eq : xs.Perm e.fresh ↔ e.active.Perm e.fresh :=
    ⟨fun a => h.symm.trans a, fun a => h.trans a⟩
  simp only [permitted, eq]

/-- Model each insertion by its original source offset. -/
inductive Piece where
  | raw (c : Char)
  | over

def restore : List Piece → List Char
  | [] => []
  | .raw c :: rest => c :: restore rest
  | .over :: rest => restore rest

def splice (offsets : List Nat) (i : Nat) : List Char → List Piece
  | [] => []
  | c :: cs =>
    let tail := splice offsets (i+1) cs
    .raw c :: (if offsets.contains (i+1) then .over :: tail else tail)

theorem restore_all (sites : List Nat) (sql : List Char) (i : Nat) :
    restore (splice sites i sql) = sql := by
  induction sql generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [splice, restore]
    split <;> simp [restore, ih]

theorem gate_required (sameAst verified : Bool)
    (h : (sameAst && verified) = true) : sameAst = true ∧ verified = true := by
  simpa using h

#print axioms no_new_grant
#print axioms stale_blocked
#print axioms wrong_code
#print axioms order_independent
#print axioms restore_all
#print axioms gate_required
end ClosingEvidence
