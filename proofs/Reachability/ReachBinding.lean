import Reachability
set_option autoImplicit false
namespace PostSQLFix.Repairability.Reach.Binding

/- A declaration is identified by its scope and physical role. Names in
   intervening scopes may shadow the name of that same declaration. -/
abbrev Scope := Finset Nat

def visible (candidate : Nat) : List Scope → Bool
  | [] => true
  | head :: tail => if candidate ∈ head then false else visible candidate tail

theorem visible_iff (x : Nat) (blocks : List Scope) :
    visible x blocks = true ↔ ∀ b ∈ blocks, x ∉ b := by
  induction blocks with
  | nil => simp [visible]
  | cons b bs ih => by_cases hx : x ∈ b <;> simp [visible,hx,ih]

/-- A proposed FK tail can use a fresh name before it is committed. An
    already committed alias may never be changed by this operation. -/
def name (old fresh : Nat) (used : Scope) (atSites : List Scope) :=
  if visible old atSites then some old else
  if fresh ∈ used then none else some fresh

theorem avoids_capture {old fresh result : Nat} {used : Scope} {sites : List Scope}
    (cover : ∀ b ∈ sites, b ⊆ used) (chosen : name old fresh used sites = some result) :
    (∀ b ∈ sites, result ∉ b) ∧ (result = old ∨ (result = fresh ∧ result ∉ used)) := by
  unfold name at chosen
  split at chosen
  next ok => cases chosen; exact ⟨(visible_iff ..).mp ok,Or.inl rfl⟩
  next =>
    split at chosen
    · cases chosen
    next absent =>
      cases chosen
      exact ⟨fun b hb inside => absent (cover b hb inside),Or.inr ⟨rfl,absent⟩⟩

theorem preserves_visible (a b : Nat) (s : Scope) (bs : List Scope)
    (ok : ∀ i ∈ bs, a ∉ i) : name a b s bs = some a := by
  simp [name,(visible_iff ..).mpr ok]

/-- Current per-site permissions. A parent read is a witness to the
    selected destination, never a source of new editing permissions. -/
structure Site where
  correlated : Bool
  writable : Bool
  parentRole : Nat
  attrId : Nat
  granted : Scope
  hidden : List Scope
  deriving DecidableEq

structure Witness where
  parentRole : Nat
  attrId : Nat
  dest : Nat
  deriving DecidableEq

def Valid (w : Witness) (s : Site) :=
  s.correlated = true ∧ s.writable = true ∧ s.parentRole = w.parentRole ∧
  s.attrId = w.attrId ∧ s.granted = {w.dest} ∧ ∀ b ∈ s.hidden, w.dest ∉ b

def check (w : Witness) (s : Site) : Bool :=
  s.correlated && s.writable && s.parentRole == w.parentRole && s.attrId == w.attrId &&
    s.granted == {w.dest} && visible w.dest s.hidden

def follow (w : Witness) (sites : List Site) :=
  !sites.isEmpty && sites.all (check w)

theorem exact_follow (w : Witness) (sites : List Site) :
    follow w sites = true ↔ sites ≠ [] ∧ ∀ s ∈ sites, Valid w s := by
  simp [follow,check,Valid,visible_iff,and_assoc]

theorem unique {u v : Witness} {sites : List Site}
    (a : follow u sites = true) (b : follow v sites = true) : u = v := by
  obtain ⟨nonempty,h⟩ := (exact_follow ..).mp a
  obtain ⟨s,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  have hu := h s mem
  have hv := ((exact_follow ..).mp b).2 s mem
  have dest : u.dest = v.dest := by
    simpa using hu.2.2.2.2.1.symm.trans hv.2.2.2.2.1
  cases u; cases v
  simp_all [Valid]

theorem one_shadow_blocks {w : Witness} {xs : List Site} {s : Site} {b : Scope}
    (hs : s ∈ xs) (hb : b ∈ s.hidden) (hidden : w.dest ∈ b) : follow w xs = false := by
  cases notNo : follow w xs with
  | false => rfl
  | true =>
    exact False.elim ((((exact_follow ..).mp notNo).2 s hs).2.2.2.2.2 b hb hidden)

theorem different_owners :
    let x : Site := ⟨true,true,1,2,{3},[]⟩
    let y : Site := { x with granted := {4} }
    follow ⟨1,2,3⟩ [x,y] = false ∧ visible 3 [{3}] = false ∧
    name 3 4 {1,2,3} [{3}] = some 4 := by decide

#check visible_iff
#print axioms visible_iff
#check avoids_capture
#print axioms avoids_capture
#check preserves_visible
#print axioms preserves_visible
#check exact_follow
#print axioms exact_follow
#check unique
#print axioms unique
#check one_shadow_blocks
#print axioms one_shadow_blocks
#check different_owners
#print axioms different_owners

private def vectors : IO Unit := do
  for i in [:128] do
    let w : Witness := ⟨0,0,1⟩
    let s : Site := ⟨i.testBit 0,i.testBit 1,if i.testBit 2 then 0 else 3,
      if i.testBit 3 then 0 else 2,if i.testBit 4 then {1} else {1,2},
      [if i.testBit 5 then ∅ else {1}]⟩
    let t : Site := ⟨true,i.testBit 6,0,0,{1},[]⟩
    IO.println s!"site {i} {follow w [s,t]}"
  for i in [:8] do
    let v := classify (i.testBit 0) (i.testBit 1) (i.testBit 2)
    IO.println s!"verdict {i} {repr v}"
#eval vectors
end PostSQLFix.Repairability.Reach.Binding
