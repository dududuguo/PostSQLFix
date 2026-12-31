import SchemaRefinement
import KernelRefinement
set_option autoImplicit false

namespace SelectSQL
open AbstractAC AC Guarantees DialectAcceptance

/-- Distinguish a SQL failure from a successful original or a lost connection. -/
inductive Entry where
  | sqlError | success | unavailable
  deriving DecidableEq

structure Stamp where
  session : Nat
  snapshot : Nat
  job : Nat
  deriving DecidableEq

structure Input where
  stamp : Stamp
  original : String
  root : Query
  entry : Entry
  render : Query → String
  k : Nat
  limit : Nat

structure Offer where
  stamp : Stamp
  fromQ : Query
  clock : Nat
  target : Query
  steps : Plan Query Op
  retained : List Fault
  deriving DecidableEq

structure Record (D : Type) where
  stamp : Stamp
  sql : String
  receipt : D

abbrev Log (D : Type) := Nat → Option (Record D)
variable {D : Type}

def tape (x : Input) (log : Log D) : Tape D := fun n => do
  let r ← log n
  guard (r.stamp == x.stamp)
  return (r.sql,r.receipt)

theorem tape_iff (x : Input) (log : Log D) (n : Nat) (sql : String) (r : D) :
    tape x log n = some (sql,r) ↔ log n = some ⟨x.stamp,sql,r⟩ := by
  unfold tape
  cases log n with
  | none => simp
  | some entry =>
    obtain ⟨tag,text,result⟩ := entry
    by_cases h : tag = x.stamp
    · simp [h,guard]
    · simp [h,guard]

def linked (d : Engine) (s : Snapshot) (q : Query) (a : Offer) :=
  ∀ f, f ∈ a.retained ↔ FaultAt d s q f ∧ FaultAt d s a.target f

def checkLinks (d : Engine) (s : Snapshot) (q : Query) (a : Offer) :=
  let shared := (analyze d s q).filter (analyze d s a.target).contains
  shared.all a.retained.contains && a.retained.all shared.contains

theorem checkLinks_iff (d : Engine) (s : Snapshot) (q : Query) (a : Offer) :
    checkLinks d s q a = true ↔ linked d s q a := by
  simp only [checkLinks, linked, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
    List.contains_iff_mem, diagnostics]
  exact ⟨fun ⟨left,right⟩ f => ⟨right f,left f⟩,
         fun h => ⟨fun f => (h f).mpr,fun f => (h f).mp⟩⟩

def task (x : Input) : Job Query Offer :=
  ⟨x.original,x.root,Offer.target,x.render,x.k,x.limit⟩

/-- The renderer may be wrong for any state. Check both endpoints, and
    check text on intermediate commits before the state can be reused. -/
def model (d : Engine) (s : Snapshot) (x : Input) :
    Instance Query Offer Fault Op Slot Value where
  job := task x
  plan _ a := a.steps
  contract := contract s.base
  checks := checks s.base
  originalError := x.entry = .sqlError ∧ Spells x.original x.root
  valid := Supported
  fault := FaultAt d s
  source p a := a.stamp = x.stamp ∧ a.fromQ = p.here ∧ a.clock = p.spent
  links q a := linked d s q a ∧ Spells (x.render a.target) a.target
  receipt p sql := Spells sql p.here
  failed := x.entry == .sqlError && parse x.original == some x.root
  analyze q := if inDomain q then some (analyze d s q) else none
  current p a := a.stamp == x.stamp && a.fromQ == p.here && a.clock == p.spent
  paired q a := checkLinks d s q a && parse (x.render a.target) == some a.target
  observed p sql := parse sql == some p.here

abbrev bound (d : Engine) (s : Snapshot) (x : Input) :=
  bindSchema (setup d s) (model d s x)

theorem adapters (d : Engine) (s : Snapshot) (x : Input) : AdapterLaws (bound d s x) where
  entry := by
    change (x.entry == .sqlError && parse x.original == some x.root) = true ↔ _
    simp only [Bool.and_eq_true, beq_iff_eq, parse_iff]
    rfl
  domain := by
    intro q
    change (∃ xs, (if inDomain q then some (analyze d s q) else none) = some xs) ↔ Supported q
    rw [←domain_iff]
    cases inDomain q <;> simp
  identity := by
    intro q xs f eq
    change (if inDomain q then some (analyze d s q) else none) = some xs at eq
    split at eq
    · cases eq
      exact diagnostics d s q f
    · contradiction
  stamp := by
    intro p u a h
    change (a.stamp == x.stamp && a.fromQ == u.here && a.clock == u.spent) = true ↔
      a.stamp = x.stamp ∧ a.fromQ = p.here ∧ a.clock = p.spent
    simp [h.1,h.2.2.2.1,and_assoc]
  migration := by
    intro q a _ _
    change (checkLinks d s q a && parse (x.render a.target) == some a.target) = true ↔ _
    simp only [Bool.and_eq_true, beq_iff_eq, parse_iff, checkLinks_iff]
    rfl
  execution := by
    intro p u _ h _ _ _
    change (parse (x.render p.here) == some u.here) = true ↔ Spells _ p.here
    rw [beq_iff_eq,h.1,parse_iff]
    rfl

abbrev live (d : Engine) (ev : Evidence D) (s : Snapshot) (x : Input) (log : Log D) :=
  attach (bound d s x) ev (tape x log)

/-- Independent of the analyzer, edit checker, gate and executable parser. -/
def policy (d : Engine) (ev : Evidence D) (s : Snapshot) (x : Input) (log : Log D) :
    Meaning Query Offer Fault where
  originalSqlError := x.entry = .sqlError ∧ Spells x.original x.root
  supported := Supported
  present := FaultAt d s
  source p a := a.stamp = x.stamp ∧ a.fromQ = p.here ∧ a.clock = p.spent
  frame q a := PlanSpec.Legal (contract s.base) q a.target a.steps
  correspondence q a := linked d s q a ∧ Spells (x.render a.target) a.target
  observedSuccess p sql := Spells sql p.here ∧
    ∃ r, log p.spent = some ⟨x.stamp,sql,r⟩ ∧ ev.valid sql r

theorem meaning_eq (d : Engine) (ev : Evidence D) (s : Snapshot) (x : Input) (log : Log D) :
    meaning (live d ev s x log) = policy d ev s x log := by
  have eq : (fun (p : Prefix Query) sql => Spells sql p.here ∧
      ∃ r, tape x log p.spent = some (sql,r) ∧ ev.valid sql r) =
    fun p sql => Spells sql p.here ∧ ∃ r, log p.spent = some ⟨x.stamp,sql,r⟩ ∧ ev.valid sql r := by
    funext p sql
    simp only [tape_iff]
  unfold meaning policy
  exact congrArg (Meaning.mk _ _ _ _ _ _) eq


/-- No implicit agreement between an analyzer and its own report is needed. -/
def run (d : Engine) (ev : Evidence D) (s : Snapshot) (x : Input)
    (log : Log D) (xs : List Offer) :=
  monitor (task x) (services (live d ev s x log)) xs

def Protected (q t : Query) :=
  t.predicate = q.predicate ∧ t.grouped = q.grouped

theorem plan_frame (k : Guarantees.Kernel) (b : Base) {q t : Query} {p : Plan Query Op}
    (legal : PlanSpec.Legal (contract b) q t p) : Protected q t := by
  have comp := k.composition _ _ _ _ _ _ (rules b)
  have ok := (comp.exactPlan _ _ _).mpr legal
  have fixed : ∀ l : Slot, (∀ o, ¬(contract b).writable q o l) → read q l = read t l := by
    intro l noWrite
    by_contra h
    obtain ⟨_,a,_,_,can,_⟩ := comp.netFrame q t p ok l h
    exact noWrite a.op can
  have w := fixed .predicate (by simp [contract])
  have g := fixed .group (by simp [contract])
  simp only [read, Sum.inr.injEq, Sum.inl.injEq] at w g
  exact ⟨w.symm,g.symm⟩

/-- Read protection from the frozen declarative trace, including retries.
    Every accepted plan uses the same original base, even in later rounds. -/
theorem trace_frame (k : Guarantees.Kernel) (d : Engine) (ev : Evidence D)
    (s : Snapshot) (x : Input) (log : Log D) (xs : List Offer) {c es z}
    (h : PostSQLFix.Trace (KernelRefinement.env (live d ev s x log) xs)
      (KernelRefinement.spec (live d ev s x log)) x.k c es z) :
    Protected c.state.q z.state.q := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons step _ ih =>
    cases step with
    | reject => exact ih
    | accept _ _ _ _ _ _ _ _ _ _ ok =>
      obtain ⟨a,_,_,legal,_⟩ := ok
      obtain ⟨hw,hg⟩ := plan_frame k s.base legal
      exact ⟨ih.1.trans hw,ih.2.trans hg⟩

/-- A single witness ties the final text, protected slots, clean state,
    charged attempt and receipt to the very same frozen execution. -/
def Delivered (d : Engine) (ev : Evidence D) (s : Snapshot) (x : Input)
    (log : Log D) (xs : List Offer) (sql : String) : Prop :=
  x.entry = .sqlError ∧ Spells x.original x.root ∧ sql ≠ x.original ∧
  let i := live d ev s x log
  ∃ q used tail es r,
    xs = used ++ tail ∧ used.length = es.length ∧ es.length ≤ x.limit ∧
    Spells sql q ∧ Protected x.root q ∧ (∀ f, ¬FaultAt d s q f) ∧
    log es.length = some ⟨x.stamp,sql,r⟩ ∧ ev.valid sql r ∧
    ∃ z : PostSQLFix.Result Query Fault Offer Offer,
      z.log = es ∧ z.last.state.q = q ∧ z.tag = .clean ∧
      PostSQLFix.run (KernelRefinement.env i xs) x.k x.root (PostSQLFix.script z) = some z

theorem deliver (k : Guarantees.Kernel) (d : Engine) (ev : Evidence D)
    (s : Snapshot) (x : Input) (log : Log D) (xs : List Offer) (sql : String)
    (pub : Published (live d ev s x log) xs sql)
    (path : KernelRefinement.Refines (live d ev s x log) xs sql) :
    Delivered d ev s x log xs sql := by
  obtain ⟨old,used,tail,es,last,cut,_,_,_,_,observed,ran,tr,_,len,clock,limit,_,_,clean⟩ := path
  change (parse sql == some last.here && agrees ev (tape x log) last.spent sql) = true at observed
  rw [Bool.and_eq_true, beq_iff_eq, parse_iff, agrees_iff] at observed
  obtain ⟨decoded,r,stamp,receipt⟩ := observed
  have frame := trace_frame k d ev s x log xs tr
  rw [tape_iff, ←clock] at stamp
  exact ⟨pub.1.1,pub.1.2,pub.2.1,last.here,used,tail,es,r,cut,len,clock.le.trans limit,
    decoded,frame,clean,stamp,receipt,_,rfl,rfl,rfl,ran⟩

structure Verified (d : Engine) (ev : Evidence D) : Prop extends Guarantees.Dialect ev where
  diagnostics : ∀ s q f, f ∈ analyze d s q ↔ FaultAt d s q f
  permissions : ∀ s q o, (setup d s).allow s.base q o = true ↔ Grant s.base q o
  reports : ∀ s x log q f, (∃ fs, (live d ev s x log).analyze q = some fs ∧ f ∈ fs) ↔
    Supported q ∧ FaultAt d s q f
  edits : ∀ s x log q a, (services (live d ev s x log)).edit q a = true ↔
    PlanSpec.Legal (contract s.base) q a.target a.steps
  exact : ∀ s x log xs sql, SelectSQL.run d ev s x log xs = some sql ↔
    Accept (task x) (policy d ev s x log) xs sql
  publish : ∀ s x log xs sql, SelectSQL.run d ev s x log xs = some sql →
    Delivered d ev s x log xs sql ∧ KernelRefinement.Refines (live d ev s x log) xs sql ∧
    Published (live d ev s x log) xs sql

theorem verify (k : Guarantees.Kernel) (d : Engine) (ev : Evidence D)
    (base : Guarantees.Dialect ev) : Verified d ev := by
  have boundProof := fun s x log =>
    base.integrated (setup d s) (model d s x) (tape x log) (rules s.base) (adapters d s x)
  refine ⟨base,diagnostics d,fun s => authorization s.base,?_,?_,?_,?_⟩
  · intro s x log q f
    have ha := adapter _ ev (tape x log) (adapters d s x)
    constructor
    · rintro ⟨fs,eq,mem⟩
      exact ⟨(ha.domain q).mp ⟨fs,eq⟩,(ha.identity q fs f eq).mp mem⟩
    · rintro ⟨v,bad⟩
      obtain ⟨fs,eq⟩ := (ha.domain q).mpr v
      exact ⟨fs,eq,(ha.identity q fs f eq).mpr bad⟩
  · intro s x log q a
    exact (k.composition _ _ _ _ _ _ (rules s.base)).exactPlan q a.target a.steps
  · intro s x log xs sql
    rw [←meaning_eq]
    exact (boundProof s x log).certified.exact xs sql
  · intro s x log xs sql ok
    let i := live d ev s x log
    let E := KernelRefinement.env i xs
    have pub := (boundProof s x log).certified.runtime.safeOutput xs sql ok
    have path := KernelRefinement.simulate i xs (rules s.base)
      (adapter _ ev _ (adapters d s x)) (k.safety E _) (k.halting E) sql ok
    exact ⟨deliver k d ev s x log xs sql pub path,path,pub⟩

/-- Altering only diagnostic evidence can change progress, never edit permission. -/
theorem Verified.sameEdits {d : Engine} {ev : Evidence D} (h : Verified d ev)
    {s t : Snapshot} (same : s.base = t.base) (x : Input) (log : Log D) (q : Query) (a : Offer) :
    (services (live d ev s x log)).edit q a = true ↔
    (services (live d ev t x log)).edit q a = true := by
  rw [h.edits,h.edits,same]

/-- Even an arbitrary renderer and a matching success receipt cannot
    authorize a different WHERE literal or a different grouping clause. -/
theorem Verified.frame {d : Engine} {ev : Evidence D} (h : Verified d ev)
    {s x log xs sql q t} (out : SelectSQL.run d ev s x log xs = some sql)
    (before : Spells x.original q) (after : Spells sql t) : Protected q t := by
  obtain ⟨_,root,_,last,_,_,_,_,_,_,_,text,frame,_⟩ := (h.publish s x log xs sql out).1
  rw [unambiguous before root,unambiguous after text]
  exact frame

end SelectSQL
