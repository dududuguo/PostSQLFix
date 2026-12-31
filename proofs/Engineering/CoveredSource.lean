import MissingTableMenu

/- An extra source option is a suggestion. Its evidence concerns the stored
   rows of a physical source on a fixed snapshot, not the final query result.
   No relation name or per-question constant participates in the proof. -/
namespace CoveredSource
open MissingTableMenu

/-- Match multiplicities for individual source rows, including duplicates. -/
def full (counts : List Nat) : Bool :=
  !counts.isEmpty && counts.all (· ≤ 1) && counts.sum == counts.length

theorem exactCount (ns : List Nat) (small : ∀ n ∈ ns, n ≤ 1) :
    ns.sum ≤ ns.length ∧ (ns.sum = ns.length ↔ ∀ n ∈ ns, n = 1) := by
  induction ns with
  | nil => simp
  | cons x xs ih =>
    simp at small
    obtain ⟨le,eq⟩ := ih small.2
    simp only [List.sum_cons,List.length_cons,List.forall_mem_cons,← eq]
    omega

theorem fullIff (ns : List Nat) :
    full ns = true ↔ ns ≠ [] ∧ ∀ n ∈ ns, n = 1 := by
  simp only [full, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
  simp
  constructor
  · rintro ⟨⟨h,s⟩,e⟩
    exact ⟨h,(exactCount ns s).2.mp e⟩
  · rintro ⟨h,e⟩
    have s : ∀ n ∈ ns, n ≤ 1 := fun n hn => Nat.le_of_eq (e n hn)
    exact ⟨⟨h,s⟩,(exactCount ns s).2.mpr e⟩

def joined {α : Type} (facts : List α) (hits : α → Nat) :=
  facts.flatMap fun x => List.replicate (hits x) x

/-- A total one-to-one lookup is stable under repetition and selection of
    fact rows. This is not uniqueness of the foreign key on the fact side. -/
theorem stable {α : Type} (store prefixRows : List α) (hits : α → Nat)
    (sub : ∀ x ∈ prefixRows, x ∈ store) (evidence : full (store.map hits)) :
    joined prefixRows hits = prefixRows := by
  have one := ((fullIff _).mp evidence).2
  induction prefixRows with
  | nil => rfl
  | cons x xs ih =>
    have h := one (hits x) (List.mem_map_of_mem (sub x (by simp)))
    have tail := ih (fun y hy => sub y (List.mem_cons_of_mem x hy))
    change List.replicate (hits x) x ++ joined xs hits = x::xs
    simp [h,tail]

/-- The adapter checks equality of physical edge endpoints, same-block
    resolution of both column references and the recorded profile. -/
structure Evidence where
  sameScope : Bool
  singleEquality : Bool
  endpointMatch : Bool
  counts : List Nat

def witnessed (e : Evidence) : Bool :=
  e.sameScope && e.singleEquality && e.endpointMatch && full e.counts

def suggest (slots : List (Site × Evidence)) (columns : List String)
    (spelling frame fresh : Bool) : Bool :=
  offers (slots.map Prod.fst) columns
    (spelling && slots.all fun s => witnessed s.2) frame fresh

theorem specification (ss : List (Site × Evidence)) (cols : List String)
    (p f n : Bool) :
    suggest ss cols p f n = true ↔
      p = true ∧ f = true ∧ n = true ∧ ss ≠ [] ∧
      ∀ s ∈ ss, s.1.clear = true ∧ s.1.reads ≠ [] ∧
        (∀ c ∈ s.1.reads, c ∈ cols) ∧ s.2.sameScope = true ∧
        s.2.singleEquality = true ∧ s.2.endpointMatch = true ∧
        s.2.counts ≠ [] ∧ ∀ m ∈ s.2.counts, m = 1 := by
  simp only [suggest, MissingTableMenu.exact, Bool.and_eq_true, List.all_eq_true,
    witnessed, fullIff, ne_eq, List.map_eq_nil_iff, List.forall_mem_map]
  constructor
  · rintro ⟨⟨hp,he⟩,hf,hn,hnil,hc⟩
    refine ⟨hp,hf,hn,hnil,fun x hx => ?_⟩
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := he x hx
    obtain ⟨i,j,k⟩ := hc x hx
    exact ⟨i,j,k,a,b,c,d⟩
  · rintro ⟨hp,hf,hn,hnil,h⟩
    refine ⟨⟨hp,fun x hx => ?_⟩,hf,hn,hnil,fun x hx => ?_⟩
    · obtain ⟨_,_,_,a,b,c,d⟩ := h x hx
      exact ⟨⟨⟨a,b⟩,c⟩,d⟩
    · obtain ⟨a,b,c,_⟩ := h x hx
      exact ⟨a,b,c⟩

theorem twoSites (a b : Site × Evidence) (cols : List String) (p f n : Bool) :
    suggest [a,b] cols p f n = suggest [b,a] cols p f n := by
  apply Bool.eq_iff_iff.mpr
  simp only [specification, List.cons_ne_nil, ne_eq, not_false_eq_true, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  grind

/-- Preserve the order and presence of the old options under a fixed cap. -/
theorem prefixKept (old extra : List String) (cap : Nat) :
    (old.take cap) <+: ((old ++ extra).take cap) := by
  induction cap generalizing old with
  | zero => simp
  | succ k ih =>
    cases old with
    | nil => simp
    | cons x xs =>
      obtain ⟨ys,h⟩ := ih xs
      exact ⟨ys,by simp [h]⟩

theorem stillScreened (old extra : List String) (reject : String → Option String)
    (choice cap : Nat) (sql : String)
    (h : submit (screen ((old ++ extra).take cap) reject) choice = some sql) :
    (sql ∈ old ∨ sql ∈ extra) ∧ reject sql = none := by
  obtain ⟨mem,ok⟩ := selectedFresh _ _ _ _ h
  exact ⟨List.mem_append.mp (List.mem_of_mem_take mem),ok⟩

#guard !full [0,2]  -- count alone would accept a lost row plus a duplicate
#guard !full []
#guard full [1,1,1]
#guard !full [1,0,1]

#print axioms exactCount
#print axioms fullIff
#print axioms stable
#print axioms specification
#print axioms twoSites
#print axioms prefixKept
#print axioms stillScreened
end CoveredSource
