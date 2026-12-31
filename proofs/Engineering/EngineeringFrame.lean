import Std

/-!
Executable contracts for MySQL CTE edits. These operate on the *source*
syntax tree after diagnosing it. Neither checker certifies SQL semantics.

A header path contains the enclosing declaration names and the final
declaration name. Inputs are normalized by the dialect adapter. Traverse
declarations in syntax order, including nested WITH blocks. Number
protected bodies by exact structural equality of the full statement with
declaration column lists erased; an ID must not be a lossy hash. This
retains anchor expressions, UNION mode, recursive references, guard,
WHERE, and every unaffected occurrence. Width is the known output arity.
Use a separate check for stars of unknown width.

Reference IDs below encode (use block, binder role, column), not text.
The same spelling in disjoint scopes can have different IDs. The adapter
checks the binding domain and slot shapes; this checker enforces uniform
edits of an old source, including occurrences in protected predicates.
-/
set_option autoImplicit false
namespace EngineeringFrame

structure Header where
  path : List String
  exports : List String
  width : Nat
  protectedBody : Nat
  deriving DecidableEq, Repr

/-- The only header operation is to make a nonempty explicit list agree
with its source arity by extending or truncating the suffix. -/
def checkAt (grants : List (List String)) (o n : Header) : Bool :=
  if o = n then true else
    o.path == n.path && o.width == n.width && o.protectedBody == n.protectedBody &&
    grants.contains o.path && !o.exports.isEmpty && !n.exports.isEmpty &&
    o.exports.length != o.width && n.exports.length == o.width &&
    decide n.exports.Nodup && !n.exports.contains "" &&
    (o.exports.isPrefixOf n.exports || n.exports.isPrefixOf o.exports)

/-- One or more edits. Duplicate declaration paths have no unique target. -/
def headerOK (grants : List (List String)) (before after : List Header) : Bool :=
  decide ((before.map Header.path).Nodup) &&
  before.length == after.length && decide (before ≠ after) &&
  (before.zip after).all (fun p => checkAt grants p.1 p.2)

/-- Independent, position-indexed specification. A grant never changes
another declaration, the arity of the query body, or the protected AST. -/
def LegalHeader (grants : List (List String)) (o n : Header) : Prop :=
  o = n ∨
    (o.path = n.path ∧ o.width = n.width ∧ o.protectedBody = n.protectedBody ∧
     o.path ∈ grants ∧ o.exports ≠ [] ∧ n.exports ≠ [] ∧
     o.exports.length ≠ o.width ∧ n.exports.length = o.width ∧
     n.exports.Nodup ∧ "" ∉ n.exports ∧
     (o.exports <+: n.exports ∨ n.exports <+: o.exports))

def LegalHeaders (grants : List (List String)) (before after : List Header) : Prop :=
  (before.map Header.path).Nodup ∧
  before.length = after.length ∧ before ≠ after ∧
  ∀ i (h : i < before.length) (k : i < after.length),
    LegalHeader grants before[i] after[i]

theorem checkAt_exact (g : List (List String)) (o n : Header) :
    checkAt g o n = true ↔ LegalHeader g o n := by
  by_cases heq : o = n
  · simp [checkAt, LegalHeader, heq]
  · simp [checkAt, LegalHeader, heq, and_assoc, List.isPrefixOf_iff_prefix]

theorem header_exact (g : List (List String)) (xs ys : List Header) :
    headerOK g xs ys = true ↔ LegalHeaders g xs ys := by
  simp only [headerOK, LegalHeaders, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
             and_assoc, List.all_eq_true]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i hx hy
    have hi : i < (xs.zip ys).length := by rw [List.length_zip]; omega
    have ht := h _ (List.getElem_mem hi)
    rw [List.getElem_zip, checkAt_exact] at ht
    exact ht
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip, checkAt_exact]
    exact h i _ _

theorem protected_frame {g : List (List String)} {xs ys : List Header}
    (hok : headerOK g xs ys = true) (i : Nat)
    (hx : i < xs.length) (hy : i < ys.length) :
    xs[i].protectedBody = ys[i].protectedBody ∧ xs[i].path = ys[i].path ∧
    xs[i].width = ys[i].width ∧ (xs[i].path ∉ g → xs[i] = ys[i]) := by
  rcases ((header_exact g xs ys).mp hok).2.2.2 i hx hy with eq | h
  · simp [eq]
  · exact ⟨h.2.2.1, h.1, h.2.1, fun no => False.elim (no h.2.2.2.1)⟩

/-- Use the first occurrence as the proposed target of each authorized
source. Reconstruct every original occurrence and compare the complete
result. No grant permits deleting an occurrence or moving the guard. -/
def edit (g : List Nat) (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  if x ∈ g then (pairs.lookup x).getD x else x

def slotsOK (grants before after : List Nat) : Bool :=
  before.map (edit grants (before.zip after)) == after

def LegalSlots (grants before after : List Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ x, x ∉ grants → f x = x) ∧ before.map f = after

private theorem lookup_image (f : Nat → Nat) (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    (xs.zip (xs.map f)).lookup x = some (f x) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases e : x = y
    · simp [e]
    · have hm : x ∈ ys := (List.mem_cons.mp hx).resolve_left e
      have neq : (x == y) = false := by simp [e]
      simp [List.lookup_cons, neq, ih hm]

theorem slots_exact (g xs ys : List Nat) :
    slotsOK g xs ys = true ↔ LegalSlots g xs ys := by
  rw [slotsOK, beq_iff_eq]
  constructor
  · intro h
    exact ⟨edit g (xs.zip ys), fun x hx => by simp [edit, hx], h⟩
  · rintro ⟨f,hf,rfl⟩
    apply List.map_congr_left
    intro x hx
    by_cases h : x ∈ g
    · simp [edit, h, lookup_image f xs x hx]
    · simp [edit, h, hf x h]

theorem unchanged {g xs ys : List Nat} (ok : slotsOK g xs ys = true)
    {x i : Nat} (old : xs[i]? = some x) (protectedRef : x ∉ g) :
    ys[i]? = some x := by
  obtain ⟨f,hf,rfl⟩ := (slots_exact _ _ _).mp ok
  simp [old,hf x protectedRef]

theorem consistent {g xs ys : List Nat} (ok : slotsOK g xs ys = true)
    {i j : Nat} (same : xs[i]? = xs[j]?) : ys[i]? = ys[j]? := by
  obtain ⟨f,_,rfl⟩ := (slots_exact _ _ _).mp ok
  simp [same]

/-- A second pass may operate on the first pass's output. The resulting
frame protects everything outside the union of granted source IDs. -/
theorem composition {g h xs ys zs : List Nat}
    (first : slotsOK g xs ys = true) (second : slotsOK h ys zs = true) :
    slotsOK (g ++ h) xs zs = true := by
  obtain ⟨f,hf,rfl⟩ := (slots_exact _ _ _).mp first
  obtain ⟨k,hk,rfl⟩ := (slots_exact _ _ _).mp second
  apply (slots_exact _ _ _).mpr
  refine ⟨k ∘ f, ?_, by simp⟩
  intro x out
  simp at out
  simp [hf x out.1, hk x out.2]

/-- A key is an exact expression ID. A newly authorized ID denotes a
diagnosed column. Modifiers are also exact IDs, with 0 for plain GROUP BY.
Before comparing these lists, apply any separately certified, consistent
binding substitutions to the old expressions in place. -/
structure Group where
  keys : List Nat
  modifiers : Nat
  deriving DecidableEq, Repr

/-- Erase authorized additions from the new list, leaving the original
sequence intact. Old duplicates stay in their original positions relative
to the other old keys. Only genuinely new keys must be nonrepeating. -/
private def insertionsOK (grants old newKeys : List Nat) : Bool :=
  let retained := newKeys.filter old.contains
  let extra := newKeys.filter (fun y => !decide (y ∈ old))
  retained == old && extra.all grants.contains && decide extra.Nodup

def groupOK (grants : List Nat) (before after : Group) : Bool :=
  before.modifiers == after.modifiers &&
    (before.keys == after.keys ||
     (before.modifiers == 0 && insertionsOK grants before.keys after.keys))

/-- A declarative edit script. Each step consumes an existing expression
without changing it, or inserts a fresh diagnosed column. -/
inductive Insertions (g old : List Nat) : List Nat → List Nat → Prop
  | done : Insertions g old [] []
  | keep {x xs ys} (known : x ∈ old) (rest : Insertions g old xs ys) :
      Insertions g old (x :: xs) (x :: ys)
  | add {x xs ys} (fresh : x ∉ old) (grant : x ∈ g) (once : x ∉ ys)
      (rest : Insertions g old xs ys) : Insertions g old xs (x :: ys)

def GroupPlan (g : List Nat) (a b : Group) : Prop :=
  a.modifiers = b.modifiers ∧
  (a.keys = b.keys ∨ (a.modifiers = 0 ∧ Insertions g a.keys a.keys b.keys))

private theorem insertions_exact (g old xs ys : List Nat) :
    (ys.filter old.contains = xs ∧
     (∀ x ∈ ys, x ∉ old → x ∈ g) ∧
     (ys.filter (fun y => !decide (y ∈ old))).Nodup) ↔
    Insertions g old xs ys := by
  constructor
  · intro h
    induction ys generalizing xs with
    | nil =>
      have eq : [] = xs := h.1
      subst xs
      exact .done
    | cons y ys ih =>
      obtain ⟨he, ha, hd⟩ := h
      have ht : ∀ x ∈ ys, x ∉ old → x ∈ g :=
        fun x hmem => ha x (List.mem_cons_of_mem _ hmem)
      by_cases known : y ∈ old
      · simp [known] at he hd
        subst xs
        exact .keep known (ih _ ⟨rfl, ht, hd⟩)
      · simp [known] at he hd
        exact .add known (ha _ (by simp) known) hd.1 (ih _ ⟨he, ht, hd.2⟩)
  · intro h
    induction h with
    | done => simp
    | @keep x xs ys known _ ih =>
      obtain ⟨he, ha, hd⟩ := ih
      simp [known, he, hd]
      exact ha
    | @add x xs ys fresh grant once _ ih =>
      obtain ⟨he, ha, hd⟩ := ih
      simp [fresh, grant, once, he, hd]
      exact ha

theorem group_exact (g : List Nat) (a b : Group) :
    groupOK g a b = true ↔ GroupPlan g a b := by
  simp only [groupOK, GroupPlan, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  rw [← insertions_exact]
  have rewriteGrants (x : Nat) : (x ∈ a.keys ∨ x ∈ g) ↔ (x ∉ a.keys → x ∈ g) := by
    by_cases h : x ∈ a.keys <;> simp [h]
  simp [insertionsOK, List.all_eq_true, and_assoc, rewriteGrants]

theorem group_preserves {g : List Nat} {a b : Group} (h : groupOK g a b = true) :
    a.modifiers = b.modifiers ∧ a.keys.Sublist b.keys ∧
    (∀ x ∈ b.keys, x ∉ a.keys → x ∈ g) := by
  obtain ⟨hm, he | ⟨_,ins⟩⟩ := (group_exact _ _ _).mp h
  · exact ⟨hm, by rw [he]; exact List.Sublist.refl _, fun x hx no => False.elim (no (he ▸ hx))⟩
  obtain ⟨hf, hg, _⟩ := (insertions_exact _ _ _ _).mpr ins
  have sub : (b.keys.filter a.keys.contains).Sublist b.keys := List.filter_sublist
  rw [hf] at sub
  exact ⟨hm, sub, hg⟩

/-- Packing both stages explicitly prevents group-key edits from using
a binding error to authorize arbitrary changes elsewhere in the query. -/
def combinedOK (bindingGrants groupGrants : List Nat) (a corrected b : Group) : Bool :=
  a.modifiers == corrected.modifiers && slotsOK bindingGrants a.keys corrected.keys &&
    groupOK groupGrants corrected b

theorem combined_preserves {g h : List Nat} {a c b : Group}
    (ok : combinedOK g h a c b = true) :
    a.modifiers = b.modifiers ∧
    ∃ f : Nat → Nat, (∀ x, x ∉ g → f x = x) ∧
      (a.keys.map f).Sublist b.keys ∧
      (∀ x ∈ b.keys, x ∉ a.keys.map f → x ∈ h) := by
  simp only [combinedOK, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hm,hs⟩,hg⟩ := ok
  obtain ⟨f,hf,eq⟩ := (slots_exact _ _ _).mp hs
  obtain ⟨hm',sub,add⟩ := group_preserves hg
  exact ⟨hm.trans hm', f, hf, by rw [eq]; exact sub, by rw [eq]; exact add⟩

/-- Explicit arity problems counted independently of other SQL faults. -/
def defects (xs : List Header) := xs.countP fun h =>
  !h.exports.isEmpty && h.exports.length != h.width

private theorem decreases_or_same (g : List (List String)) (xs ys : List Header)
    (hn : xs.length = ys.length)
    (hp : (xs.zip ys).all (fun p => checkAt g p.1 p.2) = true) :
    xs = ys ∨ defects ys < defects xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .inl rfl
    | cons => simp at hn
  | cons x xs ih =>
    cases ys with
    | nil => simp at hn
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hn
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hp
      have tail := ih ys hn hp.2
      by_cases he : x = y
      · subst y
        rcases tail with eq | lt
        · exact .inl (by rw [eq])
        · right
          simp only [defects, List.countP_cons] at lt ⊢
          omega
      · right
        obtain ⟨_,sameWidth,_,_,nonempty,_,width,bound,_⟩ :=
          ((checkAt_exact g x y).mp hp.1).resolve_left he
        have le : defects ys ≤ defects xs := by
          rcases tail with eq | lt
          · exact eq ▸ Nat.le_refl _
          · exact Nat.le_of_lt lt
        simp only [defects, List.countP_cons] at le ⊢
        simp [nonempty, width, bound, ← sameWidth]
        omega

theorem header_progress {g : List (List String)} {xs ys : List Header}
    (h : headerOK g xs ys = true) : defects ys < defects xs := by
  simp only [headerOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact (decreases_or_same g xs ys h.1.1.2 h.2).resolve_left h.1.2

/-! Counterexamples to overly broad and overly narrow checks. -/
namespace Examples

def outerDecl : Header := ⟨["q"],["x"],1,10⟩
def nested : Header := ⟨["p","q"],["x","y"],1,10⟩
def fixed : Header := {nested with exports := ["x"]}
def grants : List (List String) := [["p","q"]]

/-- WITH p AS (WITH q(x,y) AS (SELECT a FROM t) SELECT x FROM q) ...
has no root alias arity error. The inner declaration is a valid edit. -/
theorem nestedOnly :
    headerOK grants [outerDecl,nested] [outerDecl,fixed] = true ∧
    headerOK [["q"]] [outerDecl,nested] [outerDecl,fixed] = false ∧
    headerOK grants [outerDecl,nested]
      [outerDecl,{fixed with protectedBody := 11}] = false := by
  decide

/-- SELECT t.bad AS x ... WHERE t.bad > 1 inside one CTE. Both occurrences
were diagnosed. Authorizing them independently would allow different owners. -/
theorem splitReference :
    slotsOK [1] [1,1,5] [2,3,5] = false ∧
    slotsOK [1] [1,1,5] [2,2,5] = true ∧
    slotsOK [1] [1,1,5] [2,2,2] = false := by
  decide

/-- SELECT b,COUNT(*) FROM t GROUP BY a: adding b does not authorize
replacing a, introducing ROLLUP, or adding an undiagnosed RAND() key. -/
theorem protectedGroup :
    groupOK [2] ⟨[1],0⟩ ⟨[1,2],0⟩ = true ∧
    groupOK [2] ⟨[1],0⟩ ⟨[2],0⟩ = false ∧
    groupOK [2] ⟨[1],0⟩ ⟨[1,2],1⟩ = false ∧
    groupOK [2] ⟨[1],0⟩ ⟨[1,2,3],0⟩ = false := by
  decide

#guard !headerOK grants [nested] [nested]
#guard !headerOK grants [nested] [{fixed with exports := ["z"]}]
#guard !headerOK grants [nested,nested] [fixed,nested]
#guard headerOK grants [{nested with exports := ["x"], width := 2}]
  [{fixed with exports := ["x","y"], width := 2}]
#guard !headerOK grants [{nested with exports := ["x"], width := 2}]
  [{fixed with exports := ["x","x"], width := 2}]
#guard !headerOK grants [{nested with exports := ["x"], width := 2}]
  [{fixed with exports := ["x",""], width := 2}]
#guard !slotsOK [1] [1,1] [2,1]
#guard slotsOK [1,5] [1,5,1,5] [2,3,2,3]
#guard !slotsOK [1,5] [1,5,1,5] [2,3]
#guard groupOK [3] ⟨[1,2],0⟩ ⟨[1,3,2],0⟩
#guard !groupOK [3] ⟨[1,2],0⟩ ⟨[2,3,1],0⟩
#guard !groupOK [3] ⟨[1,2],0⟩ ⟨[1,3,3,2],0⟩
#guard groupOK [3] ⟨[1,1,2],0⟩ ⟨[1,1,2,3],0⟩
#guard !groupOK [3] ⟨[1,2],1⟩ ⟨[1,2,3],1⟩
#guard combinedOK [7] [2] ⟨[7,3],0⟩ ⟨[1,3],0⟩ ⟨[1,2,3],0⟩
#guard !combinedOK [7] [2] ⟨[7,3],0⟩ ⟨[1,4],0⟩ ⟨[1,2,4],0⟩
#guard !combinedOK [7] [2] ⟨[7,3],0⟩ ⟨[1,3],0⟩ ⟨[1,2],0⟩
end Examples

end EngineeringFrame
