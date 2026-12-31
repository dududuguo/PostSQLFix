import PlanRealization
import AbstractWork.Runtime

/-!
Repairability relative to a fixed environment and a declared repair language.
A path lists committed proposals only. Neither rejected attempts nor private
microsteps of a plan are path edges. F denotes stable obligation identities.
Q includes the information needed to resolve and transport those identities.
-/
set_option autoImplicit false
namespace PostSQLFix.Repairability
open AbstractAC PlanRealization

inductive Observation where
  | sqlError | rows | empty | unavailable | unchecked
  deriving DecidableEq, Repr

def executed (o : Observation) := o = .rows ∨ o = .empty
instance (o : Observation) : Decidable (executed o) := by unfold executed; infer_instance

structure Offer (I Q R : Type) where
  source : Q
  revision : Nat
  selection : Finset I
  edits : AbstractAC.Plan Q R
  target : Q
  deriving DecidableEq

/-- Requirements and their truth are independent of analyzer reports. The
    same SQL may be repairable under one schema, dialect or budget only. -/
structure Domain (I Q F R L V : Type) where
  root : Q
  text : Q → String
  supported : Q → Bool
  requirements : Q → List F
  holds : Q → F → Bool
  observe : String → Observation
  contract : Contract Q R L V
  authorized : Q → Finset I
  op : Q → I → R
  transport : Q → AbstractAC.Plan Q R → Q → Bool
  k : Nat
  limit : Nat

variable {I Q F R L V : Type}
variable (d : Domain I Q F R L V)

/-- In a fixed engine snapshot the receipt is indexed by exact SQL text.
    A second internal representation cannot give that text a new outcome. -/
def Domain.outcome (d : Domain I Q F R L V) (q : Q) := d.observe (d.text q)

def Violation (q : Q) (f : F) : Prop := f ∈ d.requirements q ∧ d.holds q f = false

variable [DecidableEq F]
def faults (q : Q) : Finset F := ((d.requirements q).filter (fun f => !d.holds q f)).toFinset

theorem mem_faults (q : Q) (f : F) : f ∈ faults d q ↔ Violation d q f := by
  simp [faults, Violation]

def Entry := d.outcome d.root = .sqlError ∧ d.supported d.root = true ∧ faults d d.root ≠ ∅

def Final (q : Q) :=
  faults d q = ∅ ∧ d.text q ≠ d.text d.root ∧ executed (d.outcome q)

def Continuous (past : List Q) (q t : Q) :=
  ∀ f ∈ faults d t, (∃ x ∈ past, f ∈ faults d x) → f ∈ faults d q

/-- All rights come from the committed source. The history condition is
    stated over earlier SQL states, without looking at a retirement cache. -/
def Edge (past : List Q) (q : Q) (a : Offer I Q R) :=
  (a.source = q ∧ a.revision = past.length) ∧ d.supported a.target = true ∧
  PlanSpec.Legal d.contract q a.target a.edits ∧
  (a.selection ⊆ d.authorized q ∧ Matches (d.op q) a.selection a.edits ∧
    d.transport q a.edits a.target = true) ∧
  (faults d a.target).card < (faults d q).card ∧ Continuous d past q a.target

/-- A successful path is nonempty and ends with an execution witness.
    Private intermediate SQL inside an edit plan is never a committed state. -/
inductive Path : List Q → Q → List (Offer I Q R) → String → Prop
  | last {h q a} : Edge d h q a → Final d a.target → Path h q [a] (d.text a.target)
  | step {h q a p sql} : Edge d h q a → faults d a.target ≠ ∅ →
      Path (q :: h) a.target p sql → Path h q (a :: p) sql

def Repairable (sql : String) : Prop :=
  Entry d ∧ 0 < d.k ∧ ∃ path, path.length ≤ d.limit ∧ Path d [] d.root path sql

/-- The input is d.root. A result-specific witness is strictly stronger
    than knowing that some repair exists. -/
def CanRepair := ∃ result, Repairable d result

/-- Check only obligations required at this endpoint. The path enforces
    frame preservation and prevents disappearing/reappearing identities. -/
def GoodOutput (sql : String) :=
  sql ≠ d.text d.root ∧ executed (d.observe sql) ∧
    ∃ q, d.supported q = true ∧ d.text q = sql ∧
      ∀ f ∈ d.requirements q, d.holds q f = true

theorem endpoint {past : List Q} {q : Q} {xs : List (Offer I Q R)} {sql : String}
    (path : Path d past q xs sql) : GoodOutput d sql := by
  induction path with
  | @last _ _ p edge done =>
    refine ⟨done.2.1,done.2.2,p.target,edge.2.1,rfl,?_⟩
    intro f req
    by_contra bad
    have found := (mem_faults d _ f).mpr ⟨req, Bool.eq_false_iff.mpr bad⟩
    rw [done.1] at found
    exact Finset.notMem_empty f found
  | step _ _ _ ih => exact ih

theorem path_bound {past : List Q} {q : Q} {xs : List (Offer I Q R)} {sql : String}
    (h : Path d past q xs sql) : 0 < xs.length ∧ xs.length ≤ (faults d q).card := by
  induction h with
  | last e _ =>
    have lt := e.2.2.2.2.1
    simp only [List.length_cons,List.length_nil]
    omega
  | step e _ _ ih =>
    have lt := e.2.2.2.2.1
    rw [List.length_cons]
    omega

/-- Implementation obligations concern only one report or one local rule. -/
structure Adapter (d : Domain I Q F R L V) where
  report : Q → Option (List F)
  checks : LocalChecks Q R L

structure Faithful (a : Adapter d) : Prop where
  domain : ∀ q, (∃ xs, a.report q = some xs) ↔ d.supported q = true
  detects : ∀ q xs f, a.report q = some xs → (f ∈ xs ↔ Violation d q f)
  rules : RuleLaws d.contract a.checks

variable [DecidableEq I] [DecidableEq Q] [DecidableEq R] (a : Adapter d)

/-- Instantiate the already verified ordered-plan monitor. A receipt is
    specific to the installed query and its exact text in this environment. -/
def machine : Instance Q (Offer I Q R) F R L V where
  job := ⟨d.text d.root,d.root,Offer.target,d.text,d.k,d.limit⟩
  plan _ p := p.edits
  contract := d.contract
  checks := a.checks
  originalError := d.outcome d.root = .sqlError
  valid q := d.supported q = true
  fault := Violation d
  source s p := p.source = s.here ∧ p.revision = s.earlier.length
  links q p := p.selection ⊆ d.authorized q ∧ Matches (d.op q) p.selection p.edits ∧
    d.transport q p.edits p.target = true
  receipt s txt := txt = d.text s.here ∧ executed (d.outcome s.here)
  failed := decide (d.outcome d.root = .sqlError)
  analyze := a.report
  current s p := decide (p.source = s.here ∧ p.revision = s.commits)
  paired q p := decide (p.selection ⊆ d.authorized q ∧
    p.selection.val.map (d.op q) = (p.edits.map Atom.op : Multiset R) ∧
    d.transport q p.edits p.target = true)
  observed s txt := decide (txt = d.text s.here ∧ executed (d.outcome s.here))

abbrev run := AC.monitor (machine d a).job (services (machine d a))

theorem adapter (faith : Faithful d a) : AdapterLaws (machine d a) where
  entry := decide_eq_true_iff
  domain := faith.domain
  identity := faith.detects
  stamp := by
    intro s p x e
    simp only [machine,decide_eq_true_eq,e.1,e.2.1]
  migration := by
    intros
    simp only [machine,Matches,decide_eq_true_eq]
  execution := by
    intro s p _ e _ _ _
    simp only [machine,decide_eq_true_eq,e.1]

omit [DecidableEq Q] [DecidableEq I] [DecidableEq R] in
theorem count_exact (faith : Faithful d a) {q : Q} {xs : List F} (hx : a.report q = some xs) :
    xs.eraseDups.length = (faults d q).card := by
  have same : xs.eraseDups.toFinset = faults d q := by
    ext f
    rw [List.mem_toFinset,List.mem_eraseDups,mem_faults,faith.detects _ _ f hx]
  rw [← same,List.toFinset_card_of_nodup (AbstractWork.Lists.nodup_eraseDups _)]

theorem clean_iff (q : Q) : AC.clean (meaning (machine d a)) q ↔ faults d q = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  simp [AC.clean,meaning,machine,Finset.Nonempty,mem_faults]

theorem terminal_iff (s : AC.Prefix Q) (t : Q) :
    AC.terminal (machine d a).job (meaning (machine d a)) s t ↔ Final d t := by
  rw [AC.terminal, clean_iff]
  simp [Final,AC.takeStep,meaning,machine]

theorem edge_iff (faith : Faithful d a) (s : AC.Prefix Q) (p : Offer I Q R)
    (supported : d.supported s.here = true) :
    AC.permitted (machine d a).job (meaning (machine d a)) s p ↔ Edge d s.earlier s.here p := by
  unfold AC.permitted Edge
  by_cases ht : d.supported p.target = true
  · obtain ⟨xs,hx⟩ := (faith.domain s.here).mpr supported
    obtain ⟨ys,hy⟩ := (faith.domain p.target).mpr ht
    have fewer := AbstractWork.Run.fewer_iff (i := machine d a) (adapter d a faith)
      (q := s.here) (t := p.target) (l := xs) (l' := ys) hx hy
    rw [count_exact d a faith hx,count_exact d a faith hy] at fewer
    change _ ∧ _ ∧ _ ∧ _ ∧ AC.fewer (meaning (machine d a)) s.here p.target ∧ _ ↔ _
    rw [fewer]
    simp only [AC.continuous,Continuous,mem_faults,meaning,machine]
  · simp [machine,meaning,ht]
/-- Every winning stream has a successful subsequence of committed
    proposals. Rejection spends budget without changing this path. -/
private theorem erase_refusals (faith : Faithful d a) {sql : String} (xs : List (Offer I Q R))
    (s : AC.Prefix Q) (valid : d.supported s.here = true)
    (win : AC.wins (machine d a).job (meaning (machine d a)) s xs sql) :
    0 < d.k ∧ ∃ ys, List.Sublist ys xs ∧ s.spent + ys.length ≤ d.limit ∧
      Path d s.earlier s.here ys sql := by
  induction xs generalizing s with
  | nil => cases win
  | cons p rest ih =>
    rw [AbstractWork.Run.wins_cons,edge_iff d a faith s p valid,terminal_iff,clean_iff] at win
    change s.retries < d.k ∧ s.spent < d.limit ∧ _ at win
    obtain ⟨hk,cap,h⟩ := win
    refine ⟨by omega,?_⟩
    rcases h with ⟨e,done,htext⟩ | ⟨e,dirty,more⟩ | ⟨_,retry⟩
    · subst sql
      exact ⟨[p],List.Sublist.cons₂ _ (List.nil_sublist _),by simp; omega,
        Path.last e done⟩
    · obtain ⟨_,ys,sub,bound,path⟩ := ih (AC.takeStep s p.target) e.2.1 more
      change s.spent+1+ys.length ≤ d.limit at bound
      exact ⟨p::ys,sub.cons₂ p,by rw [List.length_cons]; omega,Path.step e dirty path⟩
    · obtain ⟨_,ys,sub,bound,path⟩ := ih (AC.miss s) valid retry
      change s.spent+1+ys.length ≤ d.limit at bound
      exact ⟨ys,sub.cons p,by omega,path⟩

private theorem replay_path (faith : Faithful d a) (hk : 0 < d.k)
    {past : List Q} {q : Q} {xs : List (Offer I Q R)} {sql : String}
    (path : Path d past q xs sql) (valid : d.supported q = true)
    (spent : Nat) (bound : spent + xs.length ≤ d.limit) :
    AC.wins (machine d a).job (meaning (machine d a)) ⟨past,q,0,spent⟩ xs sql := by
  induction path generalizing spent with
  | @last h q p e done =>
    rw [AbstractWork.Run.wins_cons]
    change 0 < d.k ∧ spent < d.limit ∧ _
    exact ⟨hk, by simp at bound; omega, Or.inl
      ⟨(edge_iff d a faith _ p valid).mpr e, (terminal_iff d a _ _).mpr done,rfl⟩⟩
  | @step h q p tail sql e dirty _ ih =>
    rw [AbstractWork.Run.wins_cons]
    rw [List.length_cons] at bound
    change 0 < d.k ∧ spent < d.limit ∧ _
    refine ⟨hk,by omega,Or.inr (Or.inl ⟨(edge_iff d a faith _ p valid).mpr e,
      ?_,ih e.2.1 (spent+1) (by omega)⟩)⟩
    exact fun hc => dirty ((clean_iff d a _).mp hc)

/-- Stronger than a terminal validity check. Recover an actual ordered,
    budgeted path out of this very stream. No generator assumptions. -/
theorem published_path (faith : Faithful d a) {xs : List (Offer I Q R)} {sql : String}
    (h : run d a xs = some sql) :
    Entry d ∧ 0 < d.k ∧ ∃ ys, List.Sublist ys xs ∧ ys.length ≤ d.limit ∧
      Path d [] d.root ys sql := by
  obtain ⟨bad,valid,dirty,win⟩ := (AbstractWork.Run.exact (i := machine d a)
    faith.rules (adapter d a faith) xs sql).mp h
  obtain ⟨hk,ys,sub,bound,path⟩ := erase_refusals d a faith xs ⟨[],d.root,0,0⟩ valid win
  exact ⟨⟨bad,valid,fun clean => dirty ((clean_iff d a _).mpr clean)⟩,hk,ys,sub,
    by simpa using bound,path⟩

theorem path_replays (faith : Faithful d a) (entry : Entry d) (hk : 0 < d.k)
    {xs : List (Offer I Q R)} {sql : String} (bound : xs.length ≤ d.limit)
    (path : Path d [] d.root xs sql) : run d a xs = some sql := by
  exact (AbstractWork.Run.exact (i := machine d a) faith.rules (adapter d a faith) xs sql).mpr
    ⟨entry.1,entry.2.1,fun hc => entry.2.2 ((clean_iff d a _).mp hc),
     replay_path d a faith hk path entry.2.1 0 (by simpa using bound)⟩

/-- Existence is relative to the domain, not to one particular LLM. -/
theorem repairable_iff (faith : Faithful d a) (sql : String) :
    Repairable d sql ↔ ∃ xs, run d a xs = some sql := by
  constructor
  · rintro ⟨root,hk,xs,bound,path⟩
    exact ⟨xs,path_replays d a faith root hk bound path⟩
  · rintro ⟨xs,hx⟩
    obtain ⟨root,hk,ys,_,bound,path⟩ := published_path d a faith hx
    exact ⟨root,hk,ys,bound,path⟩

/-- The upstream interval, local contract and spent-budget guarantees
    also apply to paths extracted from untrusted proposals. -/
theorem publication (faith : Faithful d a) {xs : List (Offer I Q R)} {sql : String}
    (h : run d a xs = some sql) :
    Published (machine d a) xs sql ∧ Repairable d sql :=
  ⟨(AbstractWork.Run.targets (i := machine d a) faith.rules (adapter d a faith)).safeOutput _ _ h,
    (repairable_iff d a faith sql).mpr ⟨xs,h⟩⟩

#check mem_faults
#check path_bound
#check adapter
#check count_exact
#check published_path
#check path_replays
#check repairable_iff
#check publication
#print axioms mem_faults
#print axioms path_bound
#print axioms adapter
#print axioms count_exact
#print axioms published_path
#print axioms path_replays
#print axioms repairable_iff
#print axioms publication

#check clean_iff
#check terminal_iff
#check edge_iff
#print axioms clean_iff
#print axioms terminal_iff
#print axioms edge_iff

/-- No menu completeness, model quality or training assumption. -/
theorem sound (faith : Faithful d a) {xs : List (Offer I Q R)} {sql : String}
    (ok : run d a xs = some sql) :
    GoodOutput d sql ∧ CanRepair d ∧
    ∃ ys, ys.Sublist xs ∧ Path d [] d.root ys sql ∧
      ys.length ≤ min d.limit (faults d d.root).card := by
  obtain ⟨entry,hk,ys,sub,bound,path⟩ := published_path d a faith ok
  exact ⟨endpoint d path,⟨sql,entry,hk,ys,bound,path⟩,ys,sub,path,le_min bound (path_bound d path).2⟩

#check endpoint
#check sound
#print axioms endpoint
#print axioms sound

end PostSQLFix.Repairability
