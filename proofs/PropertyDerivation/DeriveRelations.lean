import PropertyDerivation
set_option autoImplicit false
namespace PostSQLFix.Derivation

/- Two different field types. The injection fixes the slot, so a patch
   can be read directly as a set of typed operator parameters. -/
namespace Pair
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
def view (t : X × Y) : Store Bool (X ⊕ Y)
  | false => .inl t.1
  | true  => .inr t.2

def rel (ts : List (X × Y)) := table [false,true] ts view

def changes (s t : X × Y) : Finset (X ⊕ Y) :=
  (if s.1 = t.1 then ∅ else {.inl t.1}) ∪
  (if s.2 = t.2 then ∅ else {.inr t.2})

def inferEdits (s : X × Y) (ts : List (X × Y)) (can : X ⊕ Y → Bool) :=
  (derive (view s) (fun _ => can) (rel ts)).image (fun p => p.image Prod.snd)

omit [DecidableEq X] [DecidableEq Y] in
theorem forward (ts : List (X × Y)) (s : X × Y) :
    Holds (view s) (rel ts) ↔ s ∈ ts := by
  rw [rel,table_iff]
  constructor
  · rintro ⟨t,h,eq⟩
    have e : s = t := Prod.ext (Sum.inl.inj (eq false (by simp))) (Sum.inr.inj (eq true (by simp)))
    exact e.symm ▸ h
  · intro h; exact ⟨s,h,by simp⟩

theorem projected (s t : X × Y) :
    (writes (view s) (record [false,true] (view t))).image Prod.snd = changes s t := by
  by_cases h : s.1 = t.1 <;> by_cases k : s.2 = t.2 <;>
    simp [writes,record,view,changes,h,k,Finset.filter_insert,Finset.filter_singleton]

theorem exact (s : X × Y) (ts : List (X × Y)) (can : X ⊕ Y → Bool) (p : Finset (X ⊕ Y)) :
    p ∈ inferEdits s ts can ↔ s ∉ ts ∧ (∀ e ∈ p, can e = true) ∧ ∃ t ∈ ts, changes s t = p := by
  rw [inferEdits,Finset.mem_image]
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨bad,rights,t,ht,rfl⟩ := (table_edits ..).mp h
    refine ⟨mt (forward ..).mpr bad,?_,t,ht,(projected s t).symm⟩
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact rights i hi
  · rintro ⟨bad,rights,t,ht,rfl⟩
    refine ⟨_,(table_edits ..).mpr ⟨mt (forward ..).mp bad,?_,t,ht,rfl⟩,projected s t⟩
    intro e he
    exact rights e.2 (by rw [← projected]; exact Finset.mem_image_of_mem _ he)
end Pair

namespace Binding
open ScopeCTE.Scope (Block Context)
open BindingOptions
abbrev Instance := Option Path ⊕ Ref

/-- A route is the actual ordered edge sequence. The relation keeps
    distinguishable routes even if both expose the same alias and field. -/
def providers (b : Block) (outer : Context) (ps : List Path) : List (Option Path × Ref) :=
  let here := visible (b :: outer)
  here.map (fun t => (none,t)) ++
    ps.flatMap fun p => ((visible ((b ++ p.added) :: outer)).filter
      (fun t => !here.contains t)).map (fun t => (some p,t))

def Provides (b : Block) (outer : Context) (ps : List Path) : Option Path × Ref → Prop
  | (none,t) => Binds (b :: outer) t
  | (some p,t) => p ∈ ps ∧ Binds ((b ++ p.added) :: outer) t ∧ ¬Binds (b :: outer) t

theorem provider_iff (b : Block) (outer : Context) (ps : List Path) (u : Option Path × Ref) :
    u ∈ providers b outer ps ↔ Provides b outer ps u := by
  obtain ⟨_|p,t⟩ := u <;> simp [providers,Provides,visible_iff]

def sameField (r : Ref) : Instance → Bool
  | .inl p => p.isSome
  | .inr t => t.2 == r.2

abbrev candidates (b : Block) (outer : Context) (ps : List Path) (r : Ref) :=
  Pair.inferEdits (none,r) (providers b outer ps) (sameField r)

theorem exact (b : Block) (outer : Context) (ps : List Path) (r : Ref) (p : Finset Instance) :
    p ∈ candidates b outer ps r ↔ ¬Binds (b :: outer) r ∧
    (∀ e ∈ p, sameField r e = true) ∧
      ∃ u, Provides b outer ps u ∧ Pair.changes (none,r) u = p := by
  rw [candidates,Pair.exact]
  simp only [provider_iff,Provides]

open BindingOptions.Example
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
theorem paths :
    candidates orders [] [buyer,seller] wrongOwner =
      {{.inl (some buyer), .inr wanted}, {.inl (some seller), .inr wanted}} ∧
    candidates orders [] [buyer,seller] wanted = {{.inl (some buyer)}, {.inl (some seller)}} ∧
    candidates (orders ++ account) [] [] wrongOwner = {{.inr wanted}} ∧
    candidates (orders ++ account) [] [buyer,seller] wanted = ∅ := by
  exact ⟨by decide,by decide,by decide,by decide⟩

end Binding

namespace Typing
open PropertyOptions.Types
abbrev Instance := Option Template ⊕ String

def result (s : Sig) : Option Template × String → Sig
  | (none,ty) => {s with ty}
  | (some r,ty) => ⟨r.op,ty,r.rest⟩

/-- Match a catalog entry by operation and by the ordered arguments
    on both sides of the damaged operand. Do not collapse template IDs. -/
def signatures (s : Sig) (accepted : List Sig) (templates : List Template) :=
  (none :: templates.map some).flatMap fun op =>
    (accepted.filter fun t => result s (op,t.ty) == t).map (fun t => (op,t.ty))

theorem member (s : Sig) (accepted : List Sig) (templates : List Template)
    (t : Option Template × String) :
    t ∈ signatures s accepted templates ↔
      t.1 ∈ none :: templates.map some ∧ result s t ∈ accepted := by
  rcases t with ⟨op,ty⟩
  simp only [signatures,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq,beq_iff_eq]
  constructor
  · rintro ⟨op',h,t,⟨ok,eq⟩,rfl,rfl⟩
    exact ⟨h,by rw [eq]; exact ok⟩
  · rintro ⟨h,ok⟩
    refine ⟨op,h,result s (op,ty),⟨ok,?_⟩,rfl,?_⟩ <;> cases op <;> rfl

def allowed (casts : Finset String) : Instance → Bool
  | .inl u => u.isSome
  | .inr t => decide (t ∈ casts)

def candidates (s : Sig) (accepted : List Sig) (templates : List Template) (casts : Finset String) :=
  Pair.inferEdits (none,s.ty) (signatures s accepted templates) (allowed casts)

theorem exact (s : Sig) (accepted : List Sig) (templates : List Template)
    (casts : Finset String) (p : Finset Instance) :
    p ∈ candidates s accepted templates casts ↔ s ∉ accepted ∧
      (∀ e ∈ p, allowed casts e = true) ∧
      ∃ t, (t.1 ∈ none :: templates.map some ∧ result s t ∈ accepted) ∧
        Pair.changes (none,s.ty) t = p := by
  rw [candidates,Pair.exact]
  simp only [member, result,List.mem_cons,true_or,true_and]

def label : PropertyOptions.Types.Edit → Instance
  | .cast a => .inr a
  | .replace r => .inl (some r)

/-- The prior one-site generator is recovered without replicating its branches. -/
theorem old_singletons (s : Sig) (accepted : List Sig) (templates : List Template)
    (casts : Finset String) (e : PropertyOptions.Types.Edit) :
    {label e} ∈ candidates s accepted templates casts ↔
    e ∈ options ⟨accepted.toFinset,casts,templates.toFinset⟩ s := by
  rw [exact,PropertyOptions.Types.exact _ _ e]
  simp only [List.mem_toFinset]
  by_cases ok : s ∈ accepted
  · simp [ok]
  cases e with
  | cast a =>
    simp only [label,ok,not_false_eq_true,true_and,permitted,apply,
      Finset.mem_singleton,forall_eq,allowed,decide_eq_true_eq]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨⟨op,ty⟩,⟨_,h⟩,eq⟩
      cases op with
      | none =>
        by_cases he : s.ty = ty <;> simp [Pair.changes,he] at eq
        subst ty; exact h
      | some op =>
        have impossible : Sum.inl (some op) ∈ ({Sum.inr a} : Finset Instance) := by
          rw [← eq]; simp [Pair.changes]
        simp at impossible
    · intro h
      have ne : s.ty ≠ a := by intro e; subst a; exact ok h
      exact ⟨(none,a),⟨List.mem_cons_self,h⟩,by simp [Pair.changes,ne]⟩
  | replace r =>
    simp only [label,ok,not_false_eq_true,true_and,permitted,apply,
      Finset.mem_singleton,forall_eq,allowed,Option.isSome_some,List.mem_toFinset]
    constructor
    · rintro ⟨⟨op,ty⟩,⟨hop,h⟩,eq⟩
      have member : Sum.inl (some r) ∈ Pair.changes (none,s.ty) (op,ty) := by rw [eq]; simp
      have same : s.ty = ty := by
        by_contra ne
        have impossible : Sum.inr ty ∈ ({Sum.inl (some r)} : Finset Instance) := by
          rw [← eq]; simp [Pair.changes,ne]
        simp at impossible
      subst ty
      cases op <;> simp [Pair.changes] at member
      subst_vars
      exact ⟨by simpa using hop,h⟩
    · rintro ⟨hr,h⟩
      exact ⟨(some r,s.ty),⟨by simp [hr],h⟩,by simp [Pair.changes]⟩

end Typing

#check Pair.forward
#print axioms Pair.forward
#check Pair.projected
#print axioms Pair.projected
#check Pair.exact
#print axioms Pair.exact
#check Binding.provider_iff
#print axioms Binding.provider_iff
#check Binding.exact
#print axioms Binding.exact
#check Binding.paths
#print axioms Binding.paths
#check Typing.member
#print axioms Typing.member
#check Typing.exact
#print axioms Typing.exact
#check Typing.old_singletons
#print axioms Typing.old_singletons

end PostSQLFix.Derivation
