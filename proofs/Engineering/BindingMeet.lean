import Lean.Data.Json
/-!
  A grant is interpreted at one original column occurrence. A binding key
  can have several occurrences and an occurrence can receive distinct
  constraints from the JOIN and the consumer. Names and aliases below are
  interned *after* the engine-specific folding used by the adapter.
-/
set_option autoImplicit false
namespace BindingMeet
structure Edit where
  same : Bool
  exactName : Bool
  foldedName : Bool
  sameRole : Bool
  alias : Nat
  star : Bool
  deriving Lean.FromJson

structure Grant where
  mode : Nat  -- 0 = rebind, 1 = qualify only, 2 = keep role/correlated
  owners : List Nat
  deriving Lean.FromJson

def permits (e : Edit) (g : Grant) : Bool :=
  let owned := g.owners.contains e.alias
  let common := g.owners.isEmpty || e.same || (owned && e.foldedName && !e.star)
  match g.mode with
  | 0 => common && !e.star
  | 1 => common && e.exactName
  | 2 => !e.star && (e.sameRole || (owned && e.foldedName))
  | _ => false

def meet (gs : List Grant) (e : Edit) : Bool :=
  !gs.isEmpty && gs.all (permits e)

theorem exact (gs : List Grant) (e : Edit) : meet gs e = true ↔
    gs ≠ [] ∧ ∀ g ∈ gs, permits e g = true := by
  simp [meet]

theorem perm {xs ys : List Grant} (p : xs.Perm ys) (e : Edit) :
    meet xs e = meet ys e := by
  apply Bool.eq_iff_iff.mpr
  rw [exact, exact]
  have len := p.length_eq
  have nonempty : xs ≠ [] ↔ ys ≠ [] := by
    simpa using (show xs.length ≠ 0 ↔ ys.length ≠ 0 by rw [len])
  simp only [p.mem_iff, nonempty]

theorem intersect {xs ys : List Grant} (x : xs ≠ []) (y : ys ≠ []) (e : Edit) :
    meet (xs ++ ys) e = (meet xs e && meet ys e) := by
  obtain ⟨a,xs,rfl⟩ := List.exists_cons_of_ne_nil x
  obtain ⟨b,ys,rfl⟩ := List.exists_cons_of_ne_nil y
  simp [meet,Bool.and_assoc]

theorem noOverwrite (xs ys : List Grant) (bad : Grant) (e : Edit)
    (h : permits e bad = false) : meet (xs ++ bad :: ys) e = false := by
  simp [meet,h]

theorem oppositeRoles {gs : List Grant} {e : Edit} {owners : List Nat}
    (fixed : ⟨2,[]⟩ ∈ gs) (other : ⟨0,owners⟩ ∈ gs) (defined : owners ≠ [])
    (exclude : e.sameRole = true → e.alias ∉ owners)
    (h : meet gs e = true) : e.same = true := by
  obtain ⟨_,all⟩ := (exact _ _).mp h
  have pin := all _ fixed
  have alt := all _ other
  simp [permits] at pin
  have no := exclude pin.2
  simp [permits,defined,no] at alt
  exact alt.1

/-- One destination per canonical identity plus per-site authority.
    Keeping the uniformity check separate prevents two compatible sites
    from silently being rebound to different names. -/
structure Use where
  identity : Nat
  destination : Nat
  edit : Edit
  grants : List Grant
def Valid (xs : List Use) : Prop :=
  (∀ a ∈ xs, meet a.grants a.edit = true) ∧
  ∀ a ∈ xs, ∀ b ∈ xs, a.identity = b.identity → a.destination = b.destination

theorem blockPermutation {xs ys : List Use} (p : xs.Perm ys) : Valid xs ↔ Valid ys := by
  simp only [Valid,p.mem_iff]

theorem uniform {xs : List Use} (h : Valid xs) {a b : Use} (ha : a ∈ xs) (hb : b ∈ xs)
    (same : a.identity = b.identity) : a.destination = b.destination ∧
    (∀ g ∈ a.grants, permits a.edit g = true) ∧ (∀ g ∈ b.grants, permits b.edit g = true) :=
  ⟨h.2 a ha b hb same, ((exact _ _).mp (h.1 a ha)).2, ((exact _ _).mp (h.1 b hb)).2⟩

#print axioms exact
#print axioms perm
#print axioms intersect
#print axioms noOverwrite
#print axioms oppositeRoles
#print axioms blockPermutation
#print axioms uniform

structure Case where
  edit : Edit
  grants : List Grant
  expected : Bool
  deriving Lean.FromJson

end BindingMeet

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "supply grants.json")
  let data ← IO.FS.readFile file
  let cases ← IO.ofExcept (Lean.fromJson? (α := Array BindingMeet.Case) (← IO.ofExcept (Lean.Json.parse data)))
  let mut yes := 0
  let mut index := 0
  for c in cases do
    let ok := BindingMeet.meet c.grants c.edit
    if ok != c.expected then throw (IO.userError s!"grant mismatch {index}")
    if ok then yes := yes+1
    index := index+1
  unless 0 < yes && yes < cases.size do throw (IO.userError "missing control")
  IO.println s!"PASS {cases.size} binding cases ({yes} allowed, {cases.size-yes} denied)"
