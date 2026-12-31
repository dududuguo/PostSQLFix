import Lean.Data.Json

/-!
Executable projections of the MySQL frame checker, independent of the
frozen kernel. The legacy predicates describe two paths through
`repair/frame.py` before the engineering repairs.

* A set-expression example has a single diagnosed binary operation with
  two SELECT branches, no stars, and no other unresolved checks. Bare NULL
  has its own constructor. A non-NULL slot is interned by exact AST identity,
  including output aliases. The outer SELECT keeps its width. Its projection
  may change (sameOuter = false) to test frame preservation.
* An alias example has one duplicate local name. A repair renames one
  source, leaving the other declaration in place. Every other AST node is
  held fixed. Use names and local bindings have already been normalized
  according to the table-name mode. A SQL adapter supplies visibility edges.

The SQL parser, scope construction and interning are outside this model.
-/
set_option autoImplicit false
namespace EngineeringSetFrame

abbrev Projection := List (Option Nat)

/-- The old SET_ARITY_MISMATCH path compared non-NULL expressions only
when a SELECT changed width. An unchanged width skipped that comparison. -/
def legacyBranch (xs ys : Projection) : Bool :=
  xs.length == ys.length || xs.filterMap id == ys.filterMap id

/-- Preconditions of the differential test: a known mismatch has gone
away. The old checker never inspected same-width outer projection changes. -/
def legacyPaddingCase (oldSeed oldStep newSeed newStep : Projection)
    (_sameOuter : Bool) : Bool :=
  oldSeed.length != oldStep.length && newSeed.length == newStep.length &&
  legacyBranch oldSeed newSeed && legacyBranch oldStep newStep

/-- One branch can append or remove a nonempty suffix of bare NULLs. -/
def suffixEdit (xs ys : Projection) : Bool :=
  if xs.length < ys.length then
    ys == xs ++ List.replicate (ys.length - xs.length) none
  else
    ys.length < xs.length && xs == ys ++ List.replicate (xs.length - ys.length) none

/-- One site, one changed branch, the enclosing projection unchanged. -/
def paddingCase (oldSeed oldStep newSeed newStep : Projection) (sameOuter : Bool) : Bool :=
  sameOuter && oldSeed.length != oldStep.length && newSeed.length == newStep.length &&
    ((oldSeed == newSeed && suffixEdit oldStep newStep) ||
     (oldStep == newStep && suffixEdit oldSeed newSeed))

/-- The CTE header, when explicit, also fixes the destination width. -/
def paddingWithWidth (width : Option Nat) (oldSeed oldStep newSeed newStep : Projection)
    (sameOuter : Bool) : Bool :=
  paddingCase oldSeed oldStep newSeed newStep sameOuter &&
    (width.isNone || width == some newSeed.length)

def SuffixPlan (xs ys : Projection) : Prop :=
  ∃ n : Nat, 0 < n ∧
    (ys = xs ++ List.replicate n none ∨ xs = ys ++ List.replicate n none)

def PaddingPlan (a b c d : Projection) (sameOuter : Bool) : Prop :=
  sameOuter = true ∧ a.length ≠ b.length ∧ c.length = d.length ∧
    ((a = c ∧ SuffixPlan b d) ∨ (b = d ∧ SuffixPlan a c))

/-- levels starts at the use block and stops just before the block
containing the duplicate source. The empty list denotes a local use.
correlated is true when every intervening scope boundary is permeable. -/
abbrev Levels := List (List String)

def reaches (levels : Levels) (correlated : Bool) (name : String) : Bool :=
  (levels.isEmpty || correlated) && !(levels.flatten.contains name)

/-- In _alias_only, previously visible uses of the new name were reserved,
but undoing the candidate's qualifier edits visited only the target SELECT. -/
def legacyAliasUse (old newName before after : String) (levels : Levels)
    (correlated : Bool) : Bool :=
  old != newName && !(before == newName && reaches levels correlated newName) &&
    before == (if levels.isEmpty && after == newName then old else after)

/-- A new use with the new qualifier must resolve to this declaration.
An unedited use must not be captured by the renamed declaration. -/
def aliasUse (old newName before after : String) (levels : Levels)
    (correlated : Bool) : Bool :=
  old != newName && !(before == newName && reaches levels correlated newName) &&
    (before == after ||
      (before == old && after == newName &&
        reaches levels correlated old && reaches levels correlated newName))

def Visible (levels : Levels) (correlated : Bool) (name : String) : Prop :=
  (levels = [] ∨ correlated = true) ∧ ∀ block ∈ levels, name ∉ block

def RenamePlan (old fresh before after : String) (levels : Levels) (corr : Bool) : Prop :=
  old ≠ fresh ∧ ¬ (before = fresh ∧ Visible levels corr fresh) ∧
    (before = after ∨
      (before = old ∧ after = fresh ∧ Visible levels corr old ∧ Visible levels corr fresh))

/-! Differential fixtures, rendered by appending `#eval EngineeringSetFrame.dump`
to this source. These fixtures use only positive, nonempty SELECT widths. -/

structure PaddingFixture where
  oldSeed : Projection
  oldStep : Projection
  newSeed : Projection
  newStep : Projection
  sameOuter : Bool
  legacy : Bool
  safe : Bool
  deriving Lean.ToJson

structure AliasFixture where
  old : String
  newName : String
  before : String
  after : String
  levels : Levels
  correlated : Bool
  legacy : Bool
  safe : Bool
  deriving Lean.ToJson

def paddingExamples : List PaddingFixture :=
  let a : Option Nat := some 1
  let b : Option Nat := some 2
  let z : Option Nat := some 9
  let n : Option Nat := none
  let inputs : List (Projection × Projection × Projection × Projection) := [
    ([a],[b,n],[a],[b]), ([a],[b,n],[a,n],[b,n]),
    ([a],[b,n],[z],[b]), ([a],[b,n],[a],[z]),
    ([a],[n,b],[a],[b]), ([a],[n,b],[n,a],[n,b]),
    ([a],[b,n,n],[a],[b]), ([a],[b,n,n],[a,n,n],[b,n,n]),
    ([a],[b,n,n],[a,n],[b,n]), ([a,n],[b],[a],[b]),
    ([a,n],[b],[a,n],[b,n]), ([a,n],[b],[a,n],[n,b]),
    ([a,b],[b,a,n],[a,b],[b,a]), ([a,b],[b,a,n],[b,a],[b,a]),
    ([a,n,b],[b,a],[a,b],[b,a]), ([a,n,b],[b,a],[a,n,b],[b,a,n]),
    ([a],[b,n],[a,n,n],[b,n,n]), ([a],[b,n],[a],[b,n]),
    ([a],[b],[a],[b]), ([a],[b],[a,n],[b,n])
  ]
  inputs.flatMap fun (x,y,u,v) =>
    [true,false].map fun p =>
      ⟨x,y,u,v,p,legacyPaddingCase x y u v p,paddingCase x y u v p⟩

def aliasExamples : List AliasFixture :=
  let paths : List (Levels × Bool) := [
    ([],true), ([[]],true), ([["z"]],true), ([["x"]],true), ([["y"]],true),
    ([["z"],["w"]],true), ([["w"],["x"]],true), ([["y"],["w"]],true),
    ([["z"]],false), ([["z"],["w"]],false)
  ]
  let pairs := [("x","y"),("x","x"),("y","y"),("z","z"),("z","y"),("x","z")]
  paths.flatMap fun (ls,corr) =>
    pairs.map fun (b,a) =>
      ⟨"x","y",b,a,ls,corr,legacyAliasUse "x" "y" b a ls corr,aliasUse "x" "y" b a ls corr⟩

def dump : IO Unit :=
  IO.println (Lean.Json.mkObj [("padding",Lean.toJson paddingExamples),
    ("alias", Lean.toJson aliasExamples)]).compress

theorem suffix_exact (xs ys : Projection) :
    suffixEdit xs ys = true ↔ SuffixPlan xs ys := by
  constructor
  · intro h
    unfold suffixEdit at h
    split at h
    · exact ⟨ys.length - xs.length, by omega, .inl (beq_iff_eq.mp h)⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact ⟨xs.length - ys.length, by omega, .inr h.2⟩
  · rintro ⟨n, hn, e | e⟩
    · subst ys
      simp [suffixEdit, hn]
    · subst xs
      simp [suffixEdit, hn]

theorem padding_exact (a b c d : Projection) (p : Bool) :
    paddingCase a b c d p = true ↔ PaddingPlan a b c d p := by
  simp only [paddingCase, PaddingPlan, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, suffix_exact, and_assoc]

private theorem atoms (xs ys : Projection) (h : SuffixPlan xs ys) :
    xs.filterMap id = ys.filterMap id := by
  obtain ⟨n,_,e|e⟩ := h
  · rw [e,List.filterMap_append,List.filterMap_replicate]
    simp
  · rw [e,List.filterMap_append,List.filterMap_replicate]
    simp

/-- Preserving ordered non-NULL expressions is a corollary, not a
sufficient condition. In particular a leading NULL cannot be moved. -/
theorem padding_preserves (a b c d : Projection) (p : Bool)
    (h : paddingCase a b c d p = true) :
    p = true ∧ a.filterMap id = c.filterMap id ∧ b.filterMap id = d.filterMap id := by
  obtain ⟨outer,_,_,⟨rfl,hb⟩|⟨rfl,ha⟩⟩ := (padding_exact _ _ _ _ _).mp h
  · exact ⟨outer,rfl,atoms _ _ hb⟩
  · exact ⟨outer,atoms _ _ ha,rfl⟩

theorem padding_refines (a b c d : Projection) (p : Bool)
    (h : paddingCase a b c d p = true) :
    legacyPaddingCase a b c d p = true := by
  obtain ⟨_,ah,bh⟩ := padding_preserves _ _ _ _ _ h
  obtain ⟨_,hm,hf,_⟩ := (padding_exact _ _ _ _ _).mp h
  simp [legacyPaddingCase, legacyBranch, hm,hf,ah,bh]

theorem reaches_exact (ls : Levels) (corr : Bool) (a : String) :
    reaches ls corr a = true ↔ Visible ls corr a := by
  simp [reaches,Visible,List.mem_flatten]

theorem alias_exact (o n b a : String) (ls : Levels) (corr : Bool) :
    aliasUse o n b a ls corr = true ↔ RenamePlan o n b a ls corr := by
  simp only [aliasUse, RenamePlan, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, reaches_exact, and_assoc]
  simp only [ne_eq, Bool.and_eq_true, beq_iff_eq, reaches_exact]

theorem changed_use (o n b a : String) (ls : Levels) (corr : Bool)
    (h : aliasUse o n b a ls corr = true) (changed : b ≠ a) :
    b = o ∧ a = n ∧ Visible ls corr o ∧ Visible ls corr n := by
  exact ((alias_exact _ _ _ _ _ _).mp h).2.2.resolve_left changed

theorem no_capture (o n b a : String) (ls : Levels) (corr : Bool)
    (h : aliasUse o n b a ls corr = true) (reachesNew : Visible ls corr n) :
    b ≠ n := by
  intro eq
  exact ((alias_exact _ _ _ _ _ _).mp h).2.1 ⟨eq,reachesNew⟩

theorem closed_boundary (o n b a : String) (ls : Levels)
    (nested : ls ≠ []) (h : aliasUse o n b a ls false = true) : b = a := by
  apply Classical.byContradiction
  intro changed
  obtain ⟨_,_,⟨openPath,_⟩,_⟩ := changed_use _ _ _ _ _ _ h changed
  exact Bool.false_ne_true (openPath.resolve_left nested)

theorem shadow_barrier (o n b a : String) (ls : Levels) (corr : Bool)
    (h : aliasUse o n b a ls corr = true)
    (shadow : ∃ block ∈ ls, o ∈ block ∨ n ∈ block) : b = a := by
  apply Classical.byContradiction
  intro changed
  obtain ⟨_,_,⟨_,vo⟩,⟨_,vn⟩⟩ := changed_use _ _ _ _ _ _ h changed
  obtain ⟨b,hb,ho|hn⟩ := shadow
  · exact vo b hb ho
  · exact vn b hb hn

end EngineeringSetFrame
