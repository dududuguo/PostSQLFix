import SelectAcceptance
set_option autoImplicit false

/- Q is a parsed program. L names a structural address (including scope and
   argument positions); V includes absence. No table names, grammar productions
   or nesting bound occur here. The parser, schema and rule declarations are
   inputs, never outcomes supplied by the repair proposer. -/
namespace Structural
open AC AbstractAC Guarantees DialectAcceptance
open SelectSQL (Entry Stamp Log)

variable {Q F R L V K D : Type}

structure Reader (Q : Type) where
  parse : String → Option Q
  denotes : String → Q → Prop
  exact : ∀ sql q, parse sql = some q ↔ denotes sql q

/-- One independent parse observation for a given string is sufficient.
    A missing or contradictory record cannot justify publication. -/
def observations [DecidableEq Q] (rows : List (String × Q)) : Reader Q where
  parse sql :=
    let answers := (rows.filter (fun r => r.1 == sql)).map Prod.snd
    match answers with
    | [] => none
    | q::qs => if qs.all (· == q) then some q else none
  denotes sql q := (sql,q) ∈ rows ∧ ∀ t, (sql,t) ∈ rows → t = q
  exact := by
    intro sql q
    let answers := (rows.filter (fun r => r.1 == sql)).map Prod.snd
    have mem (t : Q) : t ∈ answers ↔ (sql,t) ∈ rows := by
      simp [answers,List.mem_map,Prod.exists]
    simp only [←mem]
    clear mem
    change (match answers with
      | [] => none
      | p::ps => if ps.all (· == p) then some p else none) = some q ↔ _
    cases answers with
    | nil => simp
    | cons p ps =>
      simp only [List.all_eq_true,beq_iff_eq]
      constructor
      · split
        · rename_i h
          intro eq
          cases eq
          exact ⟨by simp,fun t ht => (List.mem_cons.mp ht).elim id (h t)⟩
        · intro h; contradiction
      · rintro ⟨_,all⟩
        have eq := all p (by simp)
        subst q
        rw [if_pos (fun t h => all t (by simp [h]))]

/-- A clause requires all positive facts and the absence of all excluded
    facts. Negative catalog evidence must include its visibility premise. -/
structure Clause (K : Type) where
  need : List K
  exclude : List K

def Holds (facts : List K) (c : Clause K) : Prop :=
  c.need ⊆ facts ∧ ∀ k ∈ c.exclude, k ∉ facts

def matchesFacts [DecidableEq K] (facts : List K) (c : Clause K) :=
  c.need.all facts.contains && !c.exclude.any facts.contains

theorem match_iff [DecidableEq K] (facts : List K) (c : Clause K) :
    matchesFacts facts c = true ↔ Holds facts c := by
  simp [matchesFacts,Holds]
  intro _
  exact ⟨fun h _ => h _,fun h _ hx => h hx⟩

/-- The analyzer evaluates all matching clauses. Multiple derivations of
    the same fault share one identity. Rights are rooted in the source. -/
structure Schema (Q F R L K : Type) where
  base : List K
  evidence : List K
  obligations : Q → List (F × Clause K)
  grants : Q → R → List (Clause K)
  regions : Q → R → L → List (Clause K)

variable (s : Schema Q F R L K)

def FaultAt (q : Q) (f : F) :=
  ∃ c, (f,c) ∈ s.obligations q ∧ Holds (s.base ++ s.evidence) c

def Granted (q : Q) (r : R) := ∃ c ∈ s.grants q r, Holds s.base c
def Writable (q : Q) (r : R) (l : L) := ∃ c ∈ s.regions q r l, Holds s.base c

def diagnose [DecidableEq K] (q : Q) :=
  ((s.obligations q).filter fun e => matchesFacts (s.base ++ s.evidence) e.2).map Prod.fst

theorem diagnose_iff [DecidableEq K] (q : Q) (f : F) :
    f ∈ diagnose s q ↔ FaultAt s q f := by
  simp [diagnose,FaultAt,List.mem_map,Prod.exists,match_iff]

def restrict (b : Contract Q R L V) : Contract Q R L V :=
  {b with
    grant := fun q r => b.grant q r ∧ Granted s q r
    writable := fun q r l => b.writable q r l ∧ Writable s q r l}

def check [DecidableEq K] (c : LocalChecks Q R L) : LocalChecks Q R L :=
  {c with
    granted := fun q r => c.granted q r && (s.grants q r).any (matchesFacts s.base)
    writes := fun q r l => c.writes q r l && (s.regions q r l).any (matchesFacts s.base)}

theorem ruleRefinement [DecidableEq K] {b : Contract Q R L V} {c : LocalChecks Q R L}
    (hr : RuleLaws b c) : RuleLaws (restrict s b) (check s c) where
  separates := hr.separates
  diff := hr.diff
  menu := by intro q r; simp [restrict,check,hr.menu,match_iff,Granted]
  mask := by intro q r l; simp [restrict,check,hr.mask,match_iff,Writable]
  action := hr.action
  post := hr.post

structure Job (Q : Type) where
  stamp : Stamp
  original : String
  root : Q
  entry : Entry
  render : Q → String
  k : Nat
  limit : Nat

structure Offer (Q F R : Type) where
  stamp : Stamp
  fromQ : Q
  spent : Nat
  target : Q
  plan : Plan Q R
  retained : List F
  deriving DecidableEq

variable (rd : Reader Q) (x : Job Q)

def task : AC.Job Q (Offer Q F R) :=
  ⟨x.original,x.root,Offer.target,x.render,x.k,x.limit⟩

def logFor (log : Log D) : Tape D := fun n => do
  let r ← log n
  if r.stamp == x.stamp then some (r.sql,r.receipt) else none

theorem log_iff (log : Log D) (n : Nat) (sql : String) (r : D) :
    logFor x log n = some (sql,r) ↔ log n = some ⟨x.stamp,sql,r⟩ := by
  unfold logFor
  cases log n with
  | none => simp
  | some entry =>
    obtain ⟨tag,text,result⟩ := entry
    by_cases h : tag = x.stamp <;> simp [h]

def linked (q : Q) (a : Offer Q F R) :=
  ∀ f, f ∈ a.retained ↔ FaultAt s q f ∧ FaultAt s a.target f

def linkedB [DecidableEq K] [DecidableEq F] (q : Q) (a : Offer Q F R) :=
  let shared := (diagnose s q).filter (diagnose s a.target).contains
  shared.all a.retained.contains && a.retained.all shared.contains

theorem linked_iff [DecidableEq K] [DecidableEq F] (q : Q) (a : Offer Q F R) :
    linkedB s q a = true ↔ linked s q a := by
  simp only [linkedB,linked,Bool.and_eq_true,List.all_eq_true,List.mem_filter,
    List.contains_iff_mem,diagnose_iff]
  exact ⟨fun ⟨a,b⟩ f => ⟨b f,a f⟩, fun h => ⟨fun f => (h f).mpr,fun f => (h f).mp⟩⟩

variable (b : Contract Q R L V) (c : LocalChecks Q R L)
variable [DecidableEq K] [DecidableEq Q] [DecidableEq F]

/-- Check the input and each state independently of the candidate's AST
    label. Only states with an unambiguous, matching representation exist
    in the analysis domain. Use original bytes at the source. -/
def bytes (q : Q) := if q = x.root then x.original else x.render q

def instanceOf : Instance Q (Offer Q F R) F R L V where
  job := task x
  plan _ a := a.plan
  contract := restrict s b
  checks := check s c
  originalError := x.entry = .sqlError
  valid q := rd.denotes (bytes x q) q
  fault := FaultAt s
  source p a := a.stamp = x.stamp ∧ a.fromQ = p.here ∧ a.spent = p.spent
  links := linked s
  receipt p sql := rd.denotes sql p.here
  failed := x.entry == .sqlError
  analyze q := if rd.parse (bytes x q) == some q then some (diagnose s q) else none
  current p a := a.stamp == x.stamp && a.fromQ == p.here && a.spent == p.spent
  paired := linkedB s
  observed p sql := rd.parse sql == some p.here

theorem laws : AdapterLaws (instanceOf s rd x b c) where
  entry := by change (x.entry == Entry.sqlError) = true ↔ x.entry = .sqlError; simp
  domain := by
    intro q
    change (∃ fs, (if rd.parse (bytes x q) == some q then some (diagnose s q) else none) = some fs) ↔
      rd.denotes (bytes x q) q
    rw [←rd.exact]
    by_cases h : rd.parse (bytes x q) = some q <;> simp [h]
  identity := by
    intro q xs f eq
    change (if rd.parse (bytes x q) == some q then some (diagnose s q) else none) = some xs at eq
    split at eq
    · cases eq; exact diagnose_iff s q f
    · contradiction
  stamp := by
    intro p u a h
    change (a.stamp == x.stamp && a.fromQ == u.here && a.spent == u.spent) = true ↔
      a.stamp = x.stamp ∧ a.fromQ = p.here ∧ a.spent = p.spent
    simp [h.1,h.2.2.2.1,and_assoc]
  migration := fun q a _ _ => linked_iff s q a
  execution := by
    intro p u _ h _ _ _
    change (rd.parse (x.render p.here) == some u.here) = true ↔ rd.denotes _ p.here
    rw [beq_iff_eq,h.1,rd.exact]
    rfl


variable (ev : Evidence D) (log : Log D)
abbrev live := attach (instanceOf s rd x b c) ev (logFor x log)

def policy : Meaning Q (Offer Q F R) F where
  originalSqlError := x.entry = .sqlError
  supported q := rd.denotes (bytes x q) q
  present := FaultAt s
  source p a := a.stamp = x.stamp ∧ a.fromQ = p.here ∧ a.spent = p.spent
  frame q a := PlanSpec.Legal (restrict s b) q a.target a.plan
  correspondence := linked s
  observedSuccess p sql := rd.denotes sql p.here ∧
    ∃ r, log p.spent = some ⟨x.stamp,sql,r⟩ ∧ ev.valid sql r

theorem policy_eq : meaning (live s rd x b c ev log) = policy s rd x b ev log := by
  have eq : (fun (p : Prefix Q) sql => rd.denotes sql p.here ∧
      ∃ r, logFor x log p.spent = some (sql,r) ∧ ev.valid sql r) =
    fun p sql => rd.denotes sql p.here ∧ ∃ r, log p.spent = some ⟨x.stamp,sql,r⟩ ∧ ev.valid sql r := by
    funext p sql
    simp only [log_iff]
  unfold meaning policy
  exact congrArg (Meaning.mk _ _ _ _ _ _) eq

def run (xs : List (Offer Q F R)) := monitor (task x) (services (live s rd x b c ev log)) xs

variable [DecidableEq R]

abbrev Event (Q F R : Type) := PostSQLFix.Event Q F (Offer Q F R) (Offer Q F R)

/-- A changed address must be backed by a committed event and one of its
    ordered operations. A rejected offer cannot lend its write permissions. -/
def Witness (es : List (Event Q F R)) (l : L) : Prop :=
  ∃ a : Offer Q F R, ∃ y op,
    (⟨.candidate a.target a,.accept {a} y⟩ : Event Q F R) ∈ es ∧ op ∈ a.plan ∧
    b.grant a.fromQ op.op ∧ Granted s a.fromQ op.op ∧
    b.writable a.fromQ op.op l ∧ Writable s a.fromQ op.op l

omit [DecidableEq F] [DecidableEq R] in
/-- Pin the authority to the actual proposal source. -/
theorem step_witness (kernel : Guarantees.Kernel) (hr : RuleLaws b c)
    {q : Q} {a : Offer Q F R} {l : L}
    (plan : PlanSpec.Legal (restrict s b) q a.target a.plan)
    (diff : b.read q l ≠ b.read a.target l) :
    ∃ op ∈ a.plan, (b.grant q op.op ∧ Granted s q op.op) ∧
      (b.writable q op.op l ∧ Writable s q op.op l) := by
  have comp := kernel.composition _ _ _ _ _ _ (ruleRefinement s hr)
  have ok := (comp.exactPlan _ _ _).mpr plan
  obtain ⟨pre,atom,rest,eq,mask,_⟩ := comp.netFrame _ _ _ ok l diff
  exact ⟨atom,by rw [eq]; simp,(plan.2.2.1 pre atom rest eq).1,mask⟩

theorem prefix_frame (kernel : Guarantees.Kernel) (hr : RuleLaws b c)
    (xs : List (Offer Q F R)) {p old used es last}
    (path : KernelRefinement.Paired (live s rd x b c ev log) xs p old used es last)
    (l : L) (diff : b.read p.here l ≠ b.read last.here l) : Witness s b es l := by
  induction path with
  | done => exact False.elim (diff rfl)
  | miss _ _ _ _ _ _ _ ih =>
    obtain ⟨a,y,o,mem,rest⟩ := ih diff
    exact ⟨a,y,o,List.mem_cons_of_mem _ mem,rest⟩
  | @hit p old used es last a next dirty openNow mem report accepted path ih =>
    let i := live s rd x b c ev log
    by_cases localChange : b.read p.here l ≠ b.read a.target l
    · obtain ⟨ys,_,ready,good,_⟩ :=
        (KernelRefinement.gate_iff i xs p old a mem _ _).mp accepted
      have ok := (AbstractWork.Run.bad_false ..).mp good
      have plan := (AbstractWork.Run.edit_iff (i := i) (ruleRefinement s hr) _ _).mp ok.2.2.1
      obtain ⟨op,inPlan,grant,mask⟩ := step_witness s b c kernel hr (a := a) plan localChange
      have cur : i.current p a = true := by
        unfold KernelRefinement.ready at ready
        exact (Bool.and_eq_true _ _ |>.mp ready).1
      change (a.stamp == x.stamp && a.fromQ == p.here && a.spent == p.spent) = true at cur
      simp only [Bool.and_eq_true,beq_iff_eq] at cur
      refine ⟨a,(KernelRefinement.project (install p a.target old next) next).state,op,?_,inPlan,?_⟩
      · change _ ∈ (⟨KernelRefinement.request i p old a, _⟩ : Event Q F R) :: es
        rw [KernelRefinement.request, if_pos ready]
        exact List.mem_cons_self
      · rw [cur.1.2]
        exact ⟨grant.1,grant.2,mask⟩
    · have later : b.read a.target l ≠ b.read last.here l :=
        fun he => diff ((not_not.mp localChange).trans he)
      obtain ⟨other,y,o,h,rest⟩ := ih later
      exact ⟨other,y,o,List.mem_cons_of_mem _ h,rest⟩

def PublishedSQL (xs : List (Offer Q F R)) (sql : String) :=
  x.entry = .sqlError ∧ rd.denotes x.original x.root ∧ sql ≠ x.original ∧
  ∃ q es r, rd.denotes sql q ∧ (∀ f, ¬FaultAt s q f) ∧
    (∀ l, b.read x.root l ≠ b.read q l → Witness s b es l) ∧
    log es.length = some ⟨x.stamp,sql,r⟩ ∧ ev.valid sql r ∧
    ∃ z : PostSQLFix.Result Q F (Offer Q F R) (Offer Q F R),
      z.log = es ∧ z.last.state.q = q ∧ z.tag = .clean ∧
      PostSQLFix.run (KernelRefinement.env (live s rd x b c ev log) xs)
        x.k x.root (PostSQLFix.script z) = some z

structure Verified : Prop where
  exact : ∀ xs sql, run s rd x b c ev log xs = some sql ↔
    Accept (task x) (policy s rd x b ev log) xs sql
  publish : ∀ xs sql, run s rd x b c ev log xs = some sql →
    PublishedSQL s rd x b c ev log xs sql ∧
    KernelRefinement.Refines (live s rd x b c ev log) xs sql ∧
    Published (live s rd x b c ev log) xs sql
  schema : ∀ q f, (∃ fs, (live s rd x b c ev log).analyze q = some fs ∧ f ∈ fs) ↔
    rd.denotes (bytes x q) q ∧ FaultAt s q f
  noBorrow : ∀ extra q a, (services (live {s with evidence := extra} rd x b c ev log)).edit q a =
    (services (live s rd x b c ev log)).edit q a

theorem verify (kernel : Guarantees.Kernel) (base : Guarantees.Dialect ev)
    (hr : RuleLaws b c) : Verified s rd x b c ev log := by
  let i := live s rd x b c ev log
  have ha := laws s rd x b c
  have hr' := ruleRefinement s hr
  have cert := base.run _ (logFor x log) hr' ha
  have driver := adapter _ ev (logFor x log) ha
  refine ⟨?_,?_,?_,fun _ _ _ => rfl⟩
  · intro xs sql
    rw [←policy_eq s rd x b c ev log]
    exact cert.exact xs sql
  · intro xs sql out
    let E := KernelRefinement.env i xs
    have path := KernelRefinement.simulate i xs hr' driver
      (kernel.safety E _) (kernel.halting E) sql out
    have pub := cert.runtime.safeOutput xs sql out
    refine ⟨?_,path,pub⟩
    obtain ⟨old,used,tail,es,last,cut,initial,_,paired,_,obs,ran,_,_,_,charge,_,_,_,clean⟩ := path
    have root : rd.denotes (bytes x x.root) x.root := (driver.domain _).mp ⟨_,initial⟩
    rw [bytes,if_pos rfl] at root
    change (rd.parse sql == some last.here && agrees ev (logFor x log) last.spent sql) = true at obs
    rw [Bool.and_eq_true,beq_iff_eq,rd.exact,agrees_iff] at obs
    obtain ⟨text,r,stamp,receipt⟩ := obs
    rw [log_iff,←charge] at stamp
    exact ⟨pub.1,root,pub.2.1,last.here,es,r,text,clean,
      prefix_frame s rd x b c ev log kernel hr xs paired,stamp,receipt,_,rfl,rfl,rfl,ran⟩
  · intro q f
    constructor
    · rintro ⟨fs,eq,h⟩
      exact ⟨(driver.domain q).mp ⟨_,eq⟩,(driver.identity q fs f eq).mp h⟩
    · rintro ⟨valid,h⟩
      obtain ⟨fs,eq⟩ := (driver.domain q).mpr valid
      exact ⟨fs,eq,(driver.identity q fs f eq).mpr h⟩

def All (ev : Evidence D) : Prop :=
  ∀ {Q F R L V K : Type} [DecidableEq K] [DecidableEq Q] [DecidableEq F] [DecidableEq R]
    (s : Schema Q F R L K) (rd : Reader Q) (x : Job Q)
    (b : Contract Q R L V) (c : LocalChecks Q R L) (log : Log D),
    RuleLaws b c → Verified s rd x b c ev log

end Structural
