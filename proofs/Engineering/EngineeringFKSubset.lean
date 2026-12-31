import Proofs

/-!
A verified FK path can make more than one distinct column available.
The selected binding edits form a nonempty subplan. Selection must be
uniform at every occurrence of an identity. FK evidence, alias freshness
and non-capture are still required by the structural checker.

The first two theorems concern the paper's binding plan after introducing
the role. They do not assume that adding an arbitrary JOIN preserves rows.
-/
set_option autoImplicit false
namespace EngineeringFKSubset
open PostSQLFix PostSQLFix.Binding PostSQLFix.Contracts

theorem subsetLegal (q : Query) (menu edits : List Edit) (ok : Batch.check q menu = true)
    (nonempty : edits ≠ []) (subset : ∀ e ∈ edits, e ∈ menu) :
    Batch.check q edits = true := by
  have recognized := Proofs.Final.contracts_targets.2.1.1
  obtain ⟨_,app,stable⟩ := (recognized q menu).mp ok
  exact (recognized q edits).mpr ⟨nonempty,fun e h => app e (subset e h),
    fun e h f hf => stable e (subset e h) f (subset f hf)⟩

theorem onlySelectedRetire (q : Query) (menu edits : List Edit)
    (ok : Batch.check q menu = true) (ne : edits ≠ []) (subset : ∀ e ∈ edits, e ∈ menu) :
    let u := Batch.applyAll q edits
    SlotPlan slots q u edits.toFinset ∧
    violations u = violations q \ Batch.keys edits ∧
    (violations u).card < (violations q).card := by
  have h := Proofs.Final.contracts_targets.2.1.2.2.1 q edits (subsetLegal q menu edits ok ne subset)
  exact ⟨h.1,h.2.1,h.2.2.2⟩

/-- A decision for one key may not be both selected and deferred. -/
def consistent (sites : List (Nat × Bool)) : Bool :=
  sites.all fun x => sites.all fun y => x.1 != y.1 || x.2 == y.2

def grant (sites : List (Nat × Bool)) : Bool :=
  sites.any Prod.snd && consistent sites

theorem exactSelection (sites : List (Nat × Bool)) :
    grant sites = true ↔
      (∃ i, (i,true) ∈ sites) ∧
      (∀ i, (i,true) ∈ sites → (i,false) ∉ sites) := by
  simp only [grant,consistent,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨k,b⟩,hm,hb⟩,h⟩
    change b = true at hb
    subst b
    refine ⟨⟨k,hm⟩,?_⟩
    intro i yes no
    simpa using h (i,true) yes (i,false) no
  · rintro ⟨⟨k,hk⟩,h⟩
    refine ⟨⟨(k,true),hk,rfl⟩,?_⟩
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb
    by_cases e : i = j
    · subst j
      right
      cases a <;> cases b <;> simp_all
    · exact Or.inl e

def slots4 (mask : Nat) := [(0,mask.testBit 0),(0,mask.testBit 1),
                           (1,mask.testBit 2),(1,mask.testBit 3)]

def render (mask : Nat) (joined keep : Bool) :=
  let owner := fun i => if mask.testBit i then "y" else "x"
  s!"SELECT {owner 0}.c,{owner 1}.c,{owner 2}.d FROM t x" ++
  (if joined then " JOIN u y ON x.a=y.a" else "") ++
  s!" WHERE {owner 3}.d>{if keep then 1 else 0}"

def dump : IO Unit := do
  for i in [0:16] do
    for keep in [false,true] do
      let old := keep && (slots4 i).all Prod.snd
      let current := keep && grant (slots4 i)
      IO.println (String.intercalate "\t" [toString i,toString old.toNat,toString current.toNat,
        render 0 false true,render i true keep])

#guard grant (slots4 3)
#guard grant (slots4 12)
#guard grant (slots4 15)
#guard !grant (slots4 1)
#guard !grant (slots4 7)
#guard !grant (slots4 0)
end EngineeringFKSubset
