import PathSearch

/- The publication boundary gets the projection of a committed path and a
   charged proposal stream. It cannot infer an authorized edit from counts.
   Keep the ordered-plan check in the monitor. -/
set_option autoImplicit false
namespace PostSQLFix.Repairability.Certificate
variable {F : Type} [DecidableEq F]

/-- No gap is allowed between occurrences of the same obligation. The
    specification uses membership in earlier queries, with no cached keys. -/
def CleanTrail (past : List (Finset F)) (v : Finset F) : List (Finset F) → Prop
  | [] => v = ∅
  | w :: ws => w.card < v.card ∧
    (∀ f ∈ w, (∃ u ∈ past, f ∈ u) → f ∈ v) ∧ CleanTrail (v :: past) w ws

def inspect (h v : Finset F) : List (Finset F) → Option (Finset F)
  | [] => if v = ∅ then some h else none
  | w :: ws => if w.card < v.card ∧ Disjoint h w then inspect (h ∪ (v \ w)) w ws else none

def Seen (past : List (Finset F)) (v h : Finset F) :=
  ∀ f, f ∈ h ↔ (∃ u ∈ past, f ∈ u) ∧ f ∉ v

theorem inspect_exact {past : List (Finset F)} {v h : Finset F} (s : Seen past v h)
    (ws : List (Finset F)) : (inspect h v ws).isSome = true ↔ CleanTrail past v ws := by
  induction ws generalizing past v h with
  | nil => rw [inspect,CleanTrail]; split <;> simp_all
  | cons w ws ih =>
    have sep : Disjoint h w ↔ ∀ f ∈ w, (∃ u ∈ past, f ∈ u) → f ∈ v := by
      rw [Finset.disjoint_left]
      constructor
      · intro d f fw before
        by_contra absent
        exact d ((s f).mpr ⟨before,absent⟩) fw
      · intro ok f fh fw
        exact ((s f).mp fh).2 (ok f fw ((s f).mp fh).1)
    rw [inspect,CleanTrail,← sep]
    split
    next valid =>
      rw [and_iff_right valid.1, and_iff_right valid.2]
      apply ih
      intro f
      have miss : f ∈ h → f ∉ w := fun hf => Finset.disjoint_left.mp valid.2 hf
      simp only [Finset.mem_union, Finset.mem_sdiff,List.mem_cons,or_and_right,
        exists_or,exists_eq_left]
      specialize s f
      constructor
      · rintro (hf|hf)
        · exact Or.inr ⟨(s.mp hf).1,miss hf⟩
        · exact Or.inl hf
      · rintro (hf|⟨before,hw⟩)
        · exact Or.inr hf
        · by_cases hv : f ∈ v
          · exact Or.inr ⟨hv,hw⟩
          · exact Or.inl (s.mpr ⟨before,hv⟩)
    next bad => simp only [Option.isSome_none, Bool.false_eq_true]; tauto

variable {I Q R L V : Type} (d : Domain I Q F R L V)
theorem projection {past : List Q} {q : Q} {xs : List (Offer I Q R)} {sql}
    (p : Path d past q xs sql) :
    CleanTrail (past.map (faults d)) (faults d q) (xs.map (fun x => faults d x.target)) := by
  induction p with
  | last e fin =>
    simp only [List.map_cons,List.map_nil,CleanTrail,fin.1,Finset.notMem_empty,false_implies,
      implies_true,and_true]
    simpa only [fin.1] using e.2.2.2.2.1
  | step e _ _ ih =>
    refine ⟨e.2.2.2.2.1,?_,ih⟩
    rintro f fw ⟨u,hu,mem⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact e.2.2.2.2.2 f fw ⟨x,hx,mem⟩

theorem path_passes {xs : List (Offer I Q R)} {sql} (p : Path d [] d.root xs sql) :
    (inspect ∅ (faults d d.root) (xs.map fun x => faults d x.target)).isSome = true :=
  (inspect_exact (past := []) (by simp [Seen]) _).mpr (projection d p)

structure Event where
  state : Nat
  attempt : Nat
  accepted : Bool
  deriving DecidableEq, Repr

/-- One-indexed attempt inside a state. Only a commit replenishes K. -/
inductive Paid (k : Nat) : Nat → Nat → List Event → Nat → Prop
  | done (s) : Paid k s 0 [] s
  | reject {s i es n} : i < k → Paid k s (i+1) es n →
      Paid k s i (⟨s,i+1,false⟩ :: es) n
  | accept {s i es n} : i < k → Paid k (s+1) 0 es n →
      Paid k s i (⟨s,i+1,true⟩ :: es) n

def count (k s i : Nat) : List Event → Option Nat
  | [] => if i = 0 then some s else none
  | e :: es => if e.state = s ∧ e.attempt = i+1 ∧ e.attempt ≤ k then
      if e.accepted then count k (s+1) 0 es else count k s (i+1) es
    else none

theorem count_exact (k s i n : Nat) (es : List Event) :
    count k s i es = some n ↔ Paid k s i es n := by
  constructor
  · induction es generalizing s i with
    | nil =>
      rw [count]
      split
      next hz => subst i; simp only [Option.some.injEq]; rintro rfl; exact .done _
      next => simp
    | cons e es ih =>
      obtain ⟨state,idx,b⟩ := e
      rw [count]
      split
      next valid =>
        change state = s ∧ idx = i+1 ∧ idx ≤ k at valid
        obtain ⟨rfl,rfl,hk⟩ := valid
        cases b
        · exact fun h => .reject hk (ih _ _ h)
        · exact fun h => .accept hk (ih _ _ h)
      next => simp
  · intro h
    induction h with
    | done => simp [count]
    | reject hk _ ih | accept hk _ ih => simp [count, Nat.succ_le_of_lt hk, ih]

theorem count_length {k s i n : Nat} {es : List Event} (p : Paid k s i es n) :
    s + (es.filter Event.accepted).length = n := by
  induction p with
  | done => simp
  | reject _ _ ih => simpa using ih
  | accept _ _ ih => simp; omega

/-- The authoritative receipt binds the catalog view and the entire trail.
    The trail includes SQL text and local diagnosis keys, not just the tip. -/
structure Receipt (C T : Type) where
  catalog : C
  trail : List T
  outcome : Observation
  deriving DecidableEq

variable {C T : Type} [DecidableEq C] [DecidableEq T]
def current (r : Receipt C T) (c : C) (xs : List T) : Bool :=
  r.catalog == c && r.trail == xs &&
    match r.outcome with
    | .rows | .empty => true
    | _ => false

theorem current_exact (r : Receipt C T) (c : C) (xs : List T) :
    current r c xs = true ↔ r.catalog = c ∧ r.trail = xs ∧ executed r.outcome := by
  rcases r with ⟨_,_,o⟩
  cases o <;> simp [current,executed]

#check inspect_exact
#check projection
#check path_passes
#check count_exact
#check count_length
#check current_exact
#print axioms inspect_exact
#print axioms projection
#print axioms path_passes
#print axioms count_exact
#print axioms count_length
#print axioms current_exact

/-- Publication checks for one path, after local edge authorization. The
    total attempt cap counts rejections as well as commits. -/
def audited (k cap commits : Nat) (events : List Event) :=
  decide (0 < commits ∧ events.length ≤ cap ∧ count k 0 0 events = some commits)

theorem audited_exact (k cap commits : Nat) (events : List Event) :
    audited k cap commits events = true ↔
    0 < commits ∧ events.length ≤ cap ∧ Paid k 0 0 events commits := by
  simp only [audited,decide_eq_true_eq,count_exact]

/-- Equal lengths and counts can hide a changed step or a recurrence. -/
theorem counterexamples :
    inspect (∅ : Finset Nat) {0,1,2} [{1,2},{0},∅] = none ∧
    (inspect (∅ : Finset Nat) {0,1,2} [{1,3},{3},∅]).isSome = true ∧
    current (⟨1,[0,1,2],.rows⟩ : Receipt Nat Nat) 1 [0,4,2] = false ∧
    current (⟨1,[0,1,2],.rows⟩ : Receipt Nat Nat) 2 [0,1,2] = false ∧
    audited 1 3 2 [⟨0,1,false⟩,⟨0,2,true⟩,⟨1,1,true⟩] = false ∧
    audited 2 3 2 [⟨0,1,false⟩,⟨0,2,true⟩,⟨1,1,true⟩] = true := by decide

#check audited_exact
#check counterexamples
#print axioms audited_exact
#print axioms counterexamples

private def subset (n : Nat) : Finset Nat :=
  (Finset.range 4).filter fun i => n.testBit i

/-- Differential oracle for the two independent folds. -/
private def vectors : IO Unit := do
  for x in [:16] do
    for y in [:16] do
      for z in [:16] do
        let ok := (inspect ∅ (subset x) [subset y,subset z,∅]).isSome
        IO.println s!"trail {x} {y} {z} {ok}"
  for k in [1,2] do
    for cap in [2,3] do
      for s in [:3] do
        for i in [:3] do
          for j in [:3] do
            for a in [true,false] do
              for b in [true,false] do
                let es : List Event := [⟨0,1,a⟩,⟨s,i,b⟩,⟨1,j,true⟩]
                IO.println s!"budget {k} {cap} {s} {i} {j} {a} {b} {audited k cap 2 es}"

/- The orchestration stop code also covers a static-only terminal. Keep
   that projection separate from evidence that the SQL can be published. -/
inductive Verdict where
  | incomplete | staticOnly | unverified | rows | empty
  deriving DecidableEq

def classify (clean : Bool) (o : Observation) (intact : Bool) : Verdict :=
  if !clean then .incomplete else
  match o with
  | .unchecked => .staticOnly
  | .rows => if intact then .rows else .unverified
  | .empty => if intact then .empty else .unverified
  | _ => .unverified

theorem classify_exact (clean : Bool) (o : Observation) (intact : Bool) :
    (classify clean o intact = .rows ∨ classify clean o intact = .empty) ↔
    clean = true ∧ executed o ∧ intact = true := by
  cases clean <;> cases o <;> cases intact <;> decide

theorem no_receipt (intact : Bool) :
    classify true .unchecked intact = .staticOnly := by rfl

#check classify_exact
#check no_receipt
#print axioms classify_exact
#print axioms no_receipt

#eval vectors

end PostSQLFix.Repairability.Certificate
