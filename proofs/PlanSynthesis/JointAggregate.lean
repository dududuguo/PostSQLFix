import Std
namespace JointAggregate

-- base is the bag after the original FROM, ON and WHERE. Membership
-- uses GROUP BY equality (including NULL) and SQL = on both fact keys.
variable {B F G : Type}

def inputs (same : G → B → Bool) (link : F → B → Bool)
    (g : G) (base : List B) (facts : List F) :=
  facts.filter fun f => base.any fun b => same g b && link f b

theorem membership (same : G → B → Bool) (link : F → B → Bool)
    (g : G) (bs : List B) (fs : List F) (f : F) :
    f ∈ inputs same link g bs fs ↔
    f ∈ fs ∧ ∃ b ∈ bs, same g b ∧ link f b := by
  simp [inputs,List.any_eq_true]

theorem noFanout (same : G → B → Bool) (link : F → B → Bool)
    (g : G) (bs : List B) (fs : List F) :
    (inputs same link g bs fs).Sublist fs :=
  List.filter_sublist

theorem witnesses (same : G → B → Bool) (link : F → B → Bool)
    (g : G) (bs cs : List B) (fs : List F)
    (h : ∀ f, (∃ b ∈ bs, same g b ∧ link f b) ↔ (∃ b ∈ cs, same g b ∧ link f b)) :
    inputs same link g bs fs = inputs same link g cs fs := by
  have eq : (fun f => bs.any fun b => same g b && link f b) =
            (fun f => cs.any fun b => same g b && link f b) := by
    funext f
    apply Bool.eq_iff_iff.mpr
    simpa only [List.any_eq_true, Bool.and_eq_true] using h f
  unfold inputs
  rw [eq]

theorem duplicates (same : G → B → Bool) (link : F → B → Bool)
    (g : G) (bs : List B) (fs : List F) (b : B) (hb : b ∈ bs) :
    inputs same link g (b :: bs) fs = inputs same link g bs fs := by
  apply witnesses
  intro f
  constructor
  · rintro ⟨x,hx,h⟩
    rcases List.mem_cons.mp hx with rfl | h'
    · exact ⟨_,hb,h⟩
    · exact ⟨_,h',h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x,List.mem_cons_of_mem _ hx,h⟩

-- Each accepted fact occurrence survives even with equal measure values.
theorem retain (same : G → B → Bool) (link : F → B → Bool)
    (g : G) (bs : List B) (fs : List F) (f : F)
    (h : ∃ b ∈ bs, same g b ∧ link f b) :
    inputs same link g bs (f :: fs) = f :: inputs same link g bs fs := by
  have a : (bs.any fun b => same g b && link f b) = true := by
    simpa only [List.any_eq_true,Bool.and_eq_true] using h
  simp [inputs,a]

-- The old aggregate receives its original bag, including duplicate rows.
def project {X Y : Type} (same : G → B → Bool) (link : F → B → Bool)
    (old : List B → X) (measure : List F → Y) (bs : List B) (fs : List F) (groups : List G) :=
  groups.map fun g => (old (bs.filter (same g)), measure (inputs same link g bs fs))

theorem frame {X Y : Type} (same : G → B → Bool) (link : F → B → Bool)
    (old : List B → X) (measure : List F → Y) (bs : List B) (fs : List F) (groups : List G) :
    (project same link old measure bs fs groups).map Prod.fst =
    groups.map (fun g => old (bs.filter (same g))) := by
  simp [project,Function.comp_def]

theorem cardinality {X Y : Type} (same : G → B → Bool) (link : F → B → Bool)
    (old : List B → X) (measure : List F → Y) (bs : List B) (fs : List F) (groups : List G) :
    (project same link old measure bs fs groups).length = groups.length := by
  simp [project]

def keyEq (a b : Option Nat) := a.isSome && a == b
theorem nullKeys (x : Option Nat) :
    keyEq none x = false ∧ keyEq x none = false := by cases x <;> simp [keyEq]

-- Two witnesses and two equal facts give two inputs, not four or one.
theorem multiplicity :
    inputs (fun g b : Nat => g == b) (fun (_ : Nat) _ => true) 1 [1,1,2] [4,4] = [4,4] := by
  decide

#print axioms membership
#print axioms noFanout
#print axioms witnesses
#print axioms duplicates
#print axioms retain
#print axioms frame
#print axioms cardinality
#print axioms nullKeys
#print axioms multiplicity

-- One positive conjunct on the missing measure. The base is restricted by
-- existence, not by joining every matching fact into the old aggregate.
def qualified (link : F → B → Bool) (passes : F → Bool)
    (bs : List B) (fs : List F) :=
  bs.filter fun b => fs.any fun f => passes f && link f b

theorem preserveQualified (link : F → B → Bool) (passes : F → Bool)
    (bs : List B) (fs : List F) :
    (qualified link passes bs fs).Sublist bs := List.filter_sublist

theorem singleWitness (same : G → B → Bool) (link : F → B → Bool)
    (passes : F → Bool) (g : G) (bs : List B) (fs : List F) :
    inputs same link g (qualified link passes bs fs) (fs.filter passes) =
    inputs same link g bs (fs.filter passes) := by
  unfold inputs
  apply List.filter_congr
  intro f hf
  obtain ⟨hmem,hpass⟩ := List.mem_filter.mp hf
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.and_eq_true,qualified,List.mem_filter]
  constructor
  · rintro ⟨b,⟨hb,_⟩,hs,hl⟩
    exact ⟨b,hb,hs,hl⟩
  · rintro ⟨b,hb,hs,hl⟩
    exact ⟨b,⟨hb,f,hmem,hpass,hl⟩,hs,hl⟩

#print axioms preserveQualified
#print axioms singleWitness
end JointAggregate
