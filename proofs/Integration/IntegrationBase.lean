import Proofs
import Answer
import DialectAcceptance
import SchemaDefaults

/- Shared interfaces for connecting the two frozen layers and dialects. -/
set_option autoImplicit false
open AC AbstractAC DialectAcceptance

namespace Guarantees

/-- Retain the distinct hypotheses of the two runtime invariants. -/
structure Kernel : Prop extends AbstractAC.Targets where
  safety : ∀ {Q Key Op Hint Obl : Type} [DecidableEq Key] [DecidableEq Op]
    (E : PostSQLFix.Env Q Key Op Hint) (S : PostSQLFix.Spec Q Key Op Obl),
    PostSQLFix.Runtime1 E S
  halting : ∀ {Q Key Op Hint : Type} [DecidableEq Key] [DecidableEq Op]
    (E : PostSQLFix.Env Q Key Op Hint), PostSQLFix.Runtime2 E

structure Schema : Prop where
  mode : ∀ p xs, SchemaDefaults.strict ⟨some xs,p⟩ = true ↔ "ONLY_FULL_GROUP_BY" ∈ xs
  fallback : ∀ p, SchemaDefaults.strict ⟨none,p⟩ = p
  isolation : ∀ p a b, SchemaDefaults.strict
    (SchemaDefaults.configure (SchemaDefaults.configure p a).profileStrict b) =
    SchemaDefaults.strict (SchemaDefaults.configure p b)
  functions : ∀ bare foreignName visible stored loaded name,
    MySQLDiagnostics.missing bare foreignName (SchemaDefaults.available visible stored loaded)
      name = true ↔ bare = true ∧ foreignName = true ∧ visible = true ∧
        ∃ a b, stored = some a ∧ loaded = some b ∧ name ∉ a ∧ name ∉ b
  incomplete : ∀ {B I G : Type} (derive : B → I → G → B) (s : SchemaDefaults.Schema B I G),
    s.facts.indexes = none ∨ s.facts.generated = none →
    SchemaDefaults.diagnosticView derive s = s.base
  offline : ∀ {B I G K : Type} (derive : B → I → G → B) b p
      (check : B → Bool → Option (List String) → K),
    check (SchemaDefaults.diagnosticView derive ⟨b,⟨none,none,none⟩⟩)
      (SchemaDefaults.strict ⟨none,p⟩) none = check b p none
  sameView : ∀ {B I G K : Type} (derive : B → I → G → B) b (c : SchemaDefaults.Catalog I G)
      (check : B → Bool → Option (List String) → K) d,
    check (SchemaDefaults.diagnosticView derive ⟨b,c⟩) (SchemaDefaults.strict d) c.functions =
    check (SchemaDefaults.legacy derive b c) (SchemaDefaults.strict d) c.functions
  grants : ∀ {B I G R : Type} (allow : B → R → Bool) b (c : SchemaDefaults.Catalog I G) ops,
    SchemaDefaults.checkPlan allow ⟨b,c⟩ ops = true ↔ ∀ op ∈ ops, allow b op = true

variable {Q A F R L V B I G D : Type}

/-- Only diagnosis sees the augmented view. The source query and base
    schema determine grants, including for later operators in the plan. -/
structure Setup (B I G Q F R : Type) where
  schema : SchemaDefaults.Schema B I G
  config : SchemaDefaults.Dialect
  derive : B → I → G → B
  analyze : B → Bool → Option (List String) → Q → Option (List F)
  allow : B → Q → R → Bool

def bindView (s : Setup B I G Q F R) (e : Instance Q A F R L V) (view : B) :=
  { e with
    analyze := s.analyze view (SchemaDefaults.strict s.config) s.schema.facts.functions
    checks := {e.checks with granted := s.allow s.schema.base} }

def bindSchema (s : Setup B I G Q F R) (e : Instance Q A F R L V) :=
  bindView s e (SchemaDefaults.diagnosticView s.derive s.schema)

variable [DecidableEq Q] [DecidableEq F]

/-- Exactness fixes the order of offers. Publication additionally witnesses
    the charged prefix, preserved history and final execution receipt. -/
structure Certified (i : Instance Q A F R L V) : Prop where
  exact : ∀ offers sql, monitor i.job (services i) offers = some sql ↔
    Accept i.job (meaning i) offers sql
  runtime : RuntimeTargets i
  publication : ∀ offers sql, Accept i.job (meaning i) offers sql → Published i offers sql

/-- Both properties concern the same monitor that processes the offers. -/
structure Integrated (s : Setup B I G Q F R) (e : Instance Q A F R L V)
    (d : Evidence D) (log : Tape D) : Prop where
  certified : Certified (attach (bindSchema s e) d log)
  sameOutput : ∀ offers,
    monitor e.job (services (attach (bindSchema s e) d log)) offers =
    monitor e.job (services (attach (bindView s e
      (SchemaDefaults.legacy s.derive s.schema.base s.schema.facts)) d log)) offers
  authorized : ∀ q a, (services (attach (bindSchema s e) d log)).edit q a = true →
    SchemaDefaults.checkPlan (fun b => s.allow b q) s.schema ((e.plan q a).map Atom.op) = true

structure Dialect (d : Evidence D) : Prop where
  run : ∀ {Q A F R L V : Type} [DecidableEq Q] [DecidableEq F]
      (e : Instance Q A F R L V) (log : Tape D),
    RuleLaws e.contract e.checks → AdapterLaws e → Certified (attach e d log)
  integrated : ∀ {B I G Q A F R L V : Type} [DecidableEq Q] [DecidableEq F]
      (s : Setup B I G Q F R) (e : Instance Q A F R L V) (log : Tape D),
    RuleLaws e.contract (bindSchema s e).checks → AdapterLaws (bindSchema s e) →
    Integrated s e d log

theorem kernelProof : Kernel where
  toTargets := AbstractAC.Solution.all
  safety := PostSQLFix.Proofs.Final.runtime1_holds
  halting := PostSQLFix.Proofs.Final.runtime2_holds

theorem schemaProof : Schema where
  mode := SchemaDefaults.session_wins
  fallback := SchemaDefaults.unknown_mode
  isolation := SchemaDefaults.isolation
  functions := SchemaDefaults.report_iff
  incomplete := SchemaDefaults.incomplete
  offline := SchemaDefaults.offline
  sameView := SchemaDefaults.sameValidation
  grants := SchemaDefaults.no_new_authority

theorem certify (k : Kernel) (i : Instance Q A F R L V)
    (hr : RuleLaws i.contract i.checks) (ha : AdapterLaws i)
    (exact : ∀ xs sql, monitor i.job (services i) xs = some sql ↔
      Accept i.job (meaning i) xs sql) : Certified i := by
  have rt := k.runtime _ _ _ _ _ _ i hr ha
  exact ⟨exact, rt, fun xs sql h => rt.safeOutput xs sql ((exact xs sql).mpr h)⟩

theorem combine (k : Kernel) (facts : Schema) (d : Evidence D)
    (run : ∀ {Q A F R L V : Type} [DecidableEq Q] [DecidableEq F]
        (e : Instance Q A F R L V) (log : Tape D),
      RuleLaws e.contract e.checks → AdapterLaws e → Certified (attach e d log)) :
    Dialect d where
  run := run
  integrated := by
    intro B I G Q A F R L V _ _ s e log hr ha
    refine ⟨run (bindSchema s e) log hr ha, ?_, ?_⟩
    · intro offers
      have eq : bindSchema s e =
          bindView s e (SchemaDefaults.legacy s.derive s.schema.base s.schema.facts) := by
        unfold bindSchema bindView
        rw [facts.sameView s.derive s.schema.base s.schema.facts s.analyze s.config]
      rw [eq]
    · intro q a accepted
      have legal := ((k.composition _ _ _ _ e.contract (bindSchema s e).checks hr).exactPlan
        q (e.job.target a) (e.plan q a)).mp accepted
      refine (facts.grants (fun b => s.allow b q) s.schema.base s.schema.facts _).mpr ?_
      intro op mem
      obtain ⟨atom, occurs, rfl⟩ := List.mem_map.mp mem
      obtain ⟨front, rest, split⟩ := List.mem_iff_append.mp occurs
      exact (hr.menu q atom.op).mpr (legal.2.2.1 front atom rest split).1

end Guarantees
