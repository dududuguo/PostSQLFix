import Repairability
set_option autoImplicit false

/- A finite reference explorer. It never calls the monitor, guesses a
   bound on path depth, or declares a failed sample irreparable. -/
namespace PostSQLFix.Repairability
open AbstractAC PlanRealization
variable {I Q F R L V : Type}
variable (d : Domain I Q F R L V) (a : Adapter d)

/-- The query at the start of a plan fixes the occurrence identities and
    all grants. The next micro-result may read a different intermediate Q. -/
structure Search (d : Domain I Q F R L V) where
  needs : Q → I → Finset (Finset I)
  next : Q → Q → I → Finset Q

variable (g : Search d)
def generator (q : Q) : Generator I Q R := ⟨d.op q,g.needs q,g.next q⟩

structure Adequate : Prop where
  coverage : ∀ q, d.supported q = true →
    Covers d.contract (generator d g q) q (d.authorized q)
  ordering : ∀ q, d.supported q = true →
    Justified d.contract (generator d g q) q (d.authorized q)

variable [DecidableEq F]
def Tracks (past : List Q) (q : Q) (retired : Finset F) :=
  ∀ f, f ∈ retired ↔ (∃ x ∈ past, f ∈ faults d x) ∧ f ∉ faults d q

theorem tracks_initial : Tracks d [] d.root ∅ := by simp [Tracks]

theorem disjoint_iff {h : List Q} {q t : Q} {r : Finset F} (hr : Tracks d h q r) :
    Disjoint r (faults d t) ↔ Continuous d h q t := by
  rw [Finset.disjoint_left]
  constructor
  · intro hdis f hf old
    by_contra gone
    exact hdis ((hr f).mpr ⟨old,gone⟩) hf
  · intro cont f hf live
    obtain ⟨past,gone⟩ := (hr f).mp hf
    exact gone (cont f live past)

theorem tracks_step {h : List Q} {q t : Q} {r : Finset F} (hr : Tracks d h q r)
    (safe : Disjoint r (faults d t)) :
    Tracks d (q :: h) t (r ∪ (faults d q \ faults d t)) := by
  intro f
  have sep : f ∈ r → f ∉ faults d t := fun hf => Finset.disjoint_left.mp safe hf
  simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_cons, or_and_right,
    exists_or,exists_eq_left]
  have hx := hr f
  constructor
  · rintro (hf|hf)
    · exact Or.inr ⟨(hx.mp hf).1,sep hf⟩
    · exact Or.inl hf
  · rintro (hf|⟨past,hn⟩)
    · exact Or.inr hf
    · by_cases now : f ∈ faults d q
      · exact Or.inr ⟨now,hn⟩
      · exact Or.inl (hx.mpr ⟨past,now⟩)

variable [DecidableEq I] [DecidableEq Q] [DecidableEq R]

def choices (q : Q) (revision : Nat) : Finset (Offer I Q R) :=
  (d.authorized q).powerset.biUnion fun S =>
    (realize (generator d g q) a.checks q S).image fun w =>
      let p := PlanRealization.script (d.op q) w
      ⟨q,revision,S,p,PlanSpec.last q p⟩

def allowed (q : Q) (r : Finset F) (p : Offer I Q R) : Bool :=
  d.supported p.target && d.transport q p.edits p.target &&
  decide ((faults d p.target).card < (faults d q).card) && decide (Disjoint r (faults d p.target))

def advance (r : Finset F) (q t : Q) := r ∪ (faults d q \ faults d t)

/-- A search node includes history. Only a complete, legal joint draft can
    become a successor. A clean draft without a receipt has no successors. -/
def explorePaths : Nat → Q → Nat → Finset F → Finset String
  | 0, _, _, _ => ∅
  | n+1, q, rev, r =>
    ((choices d a g q rev).filter (fun p => allowed d q r p = true)).biUnion fun p =>
      if faults d p.target = ∅ then
        if d.text p.target ≠ d.text d.root ∧ executed (d.outcome p.target)
          then {d.text p.target} else ∅
      else explorePaths n p.target (rev+1) (advance d r q p.target)

def outputs : Finset String :=
  if d.outcome d.root = .sqlError ∧ d.supported d.root = true ∧ faults d d.root ≠ ∅ ∧ 0 < d.k
  then explorePaths d a g (min d.limit (faults d d.root).card) d.root 0 ∅ else ∅

private theorem offered_sound (hrules : RuleLaws d.contract a.checks)
    {past : List Q} {q : Q} {r : Finset F} (track : Tracks d past q r)
    {p : Offer I Q R} (found : p ∈ choices d a g q past.length) (ok : allowed d q r p = true) :
    Edge d past q p := by
  obtain ⟨S,hS,hw⟩ := Finset.mem_biUnion.mp found
  obtain ⟨w,mem,rfl⟩ := Finset.mem_image.mp hw
  have good := PlanRealization.sound hrules mem
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨⟨rfl,rfl⟩,ok.1.1.1,good.2,⟨Finset.mem_powerset.mp hS,
    (label_iff _ _).mpr ⟨w,good.1,rfl⟩,ok.1.1.2⟩,
    ok.1.2,(disjoint_iff d track).mp ok.2⟩

private theorem offered_complete (hrules : RuleLaws d.contract a.checks) (ha : Adequate d g)
    {past : List Q} {q : Q} {r : Finset F} (valid : d.supported q = true)
    (track : Tracks d past q r) {p : Offer I Q R} (e : Edge d past q p) :
    p ∈ (choices d a g q past.length).filter (fun p => allowed d q r p = true) := by
  rcases p with ⟨src,rev,S,edits,dst⟩
  change (src = q ∧ rev = past.length) ∧ d.supported dst = true ∧
    PlanSpec.Legal d.contract q dst edits ∧
    (S ⊆ d.authorized q ∧ Matches (d.op q) S edits ∧ d.transport q edits dst = true) ∧
    (faults d dst).card < (faults d q).card ∧ Continuous d past q dst at e
  obtain ⟨⟨rfl,rfl⟩,sup,leg,⟨sub,m,tr⟩,drop,cont⟩ := e
  have safe := (disjoint_iff d track).mpr cont
  refine Finset.mem_filter.mpr ⟨?_,by simp [allowed,sup,tr,drop,safe]⟩
  obtain ⟨w,mem,eq⟩ := (ordered_exact hrules (ha.coverage _ valid)
    (ha.ordering _ valid) sub edits).mpr ⟨m,by rw [leg.2.1]; exact leg⟩
  refine Finset.mem_biUnion.mpr ⟨S,Finset.mem_powerset.mpr sub,Finset.mem_image.mpr ⟨w,mem,?_⟩⟩
  change PlanRealization.script (d.op src) w = edits at eq
  simp only [eq,leg.2.1]

/-- No coverage or priority assumption is needed in this direction. -/
theorem found_path (hrules : RuleLaws d.contract a.checks)
    (fuel : Nat) {past : List Q} {q : Q} {r : Finset F} (track : Tracks d past q r)
    {sql : String} (found : sql ∈ explorePaths d a g fuel q past.length r) :
    ∃ xs, xs.length ≤ fuel ∧ Path d past q xs sql := by
  induction fuel generalizing past q r with
  | zero => simp [explorePaths] at found
  | succ n ih =>
    rw [explorePaths] at found
    obtain ⟨p,hm,m⟩ := Finset.mem_biUnion.mp found
    obtain ⟨mem,ok⟩ := Finset.mem_filter.mp hm
    have e := offered_sound d a g hrules track mem ok
    split at m
    next clean =>
      split at m
      next done =>
        rw [Finset.mem_singleton] at m
        subst sql
        exact ⟨[p],by simp,Path.last e ⟨clean,done⟩⟩
      next => simp at m
    next dirty =>
      have next := tracks_step d track ((disjoint_iff d track).mpr e.2.2.2.2.2)
      obtain ⟨xs,bound,path⟩ := ih next m
      exact ⟨p::xs,by simpa,Path.step e dirty path⟩

theorem path_found (hrules : RuleLaws d.contract a.checks) (ha : Adequate d g)
    {past : List Q} {q : Q} {xs : List (Offer I Q R)} {sql : String}
    (path : Path d past q xs sql) (valid : d.supported q = true)
    {r : Finset F} (track : Tracks d past q r) (fuel : Nat) (bound : xs.length ≤ fuel) :
    sql ∈ explorePaths d a g fuel q past.length r := by
  induction path generalizing r fuel with
  | @last h q p e done =>
    cases fuel with
    | zero => simp at bound
    | succ n =>
      rw [explorePaths]
      exact Finset.mem_biUnion.mpr ⟨p,offered_complete d a g hrules ha valid track e,
        by rw [if_pos done.1,if_pos done.2]; exact Finset.mem_singleton_self _⟩
  | @step h q p xs sql e dirty _ ih =>
    cases fuel with
    | zero => simp at bound
    | succ n =>
      rw [explorePaths]
      refine Finset.mem_biUnion.mpr ⟨p,offered_complete d a g hrules ha valid track e,?_⟩
      rw [if_neg dirty]
      exact ih e.2.1 (tracks_step d track ((disjoint_iff d track).mpr e.2.2.2.2.2))
        n (by simpa using bound)
/-- Even an incomplete generator cannot make an illegal path legal. -/
theorem search_sound (rules : RuleLaws d.contract a.checks) {sql : String}
    (h : sql ∈ outputs d a g) : Repairable d sql := by
  unfold outputs at h
  split at h
  next e =>
    obtain ⟨xs,bound,path⟩ := found_path d a g rules _ (tracks_initial d) h
    exact ⟨⟨e.1,e.2.1,e.2.2.1⟩,e.2.2.2,xs,le_trans bound (min_le_left ..),path⟩
  next => simp at h

theorem search_complete (rules : RuleLaws d.contract a.checks) (ha : Adequate d g)
    {sql : String} (h : Repairable d sql) : sql ∈ outputs d a g := by
  obtain ⟨⟨bad,ok,dirty⟩,hk,xs,bound,path⟩ := h
  rw [outputs,if_pos ⟨bad,ok,dirty,hk⟩]
  exact path_found d a g rules ha path ok (tracks_initial d) _
    (le_min bound (path_bound d path).2)

theorem search_exact (rules : RuleLaws d.contract a.checks) (ha : Adequate d g) (sql : String) :
    sql ∈ outputs d a g ↔ Repairable d sql :=
  ⟨search_sound d a g rules, search_complete d a g rules ha⟩

/-- All three views coincide for the full finite reference explorer.
    The existential is over *some* stream, never all sampled streams. -/
theorem closed_loop (faith : Faithful d a) (ha : Adequate d g) (sql : String) :
    (sql ∈ outputs d a g ↔ Repairable d sql) ∧
    (Repairable d sql ↔ ∃ xs, run d a xs = some sql) :=
  ⟨search_exact d a g faith.rules ha sql, repairable_iff d a faith sql⟩

theorem no_path (faith : Faithful d a) (ha : Adequate d g) :
    outputs d a g = ∅ ↔ ∀ xs, run d a xs = none := by
  constructor
  · intro empty xs
    cases h : run d a xs with
    | none => rfl
    | some sql =>
      have mem := search_complete d a g faith.rules ha (publication d a faith h).2
      simp [empty] at mem
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro sql mem
    obtain ⟨xs,yes⟩ := (repairable_iff d a faith sql).mp (search_sound d a g faith.rules mem)
    rw [h xs] at yes
    cases yes

#check tracks_initial
#check disjoint_iff
#check tracks_step
#check found_path
#check path_found
#check search_sound
#check search_complete
#check search_exact
#check closed_loop
#check no_path
#print axioms tracks_initial
#print axioms disjoint_iff
#print axioms tracks_step
#print axioms found_path
#print axioms path_found
#print axioms search_sound
#print axioms search_complete
#print axioms search_exact
#print axioms closed_loop
#print axioms no_path

end PostSQLFix.Repairability
