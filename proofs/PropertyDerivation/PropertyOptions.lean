import Proofs.Contracts.Lift

/-!
Local candidate generation for the paper's S-Group, S-Type and S-LiftAgg.
Compare each generator with an independent forward check at the diagnosed site.
Inputs are normalized. No inference about intent or execution is made here.
-/
set_option autoImplicit false
namespace PostSQLFix.PropertyOptions

def Exact {α : Type} (xs : Finset α) (valid : α → Prop) : Prop :=
  ∀ x, x ∈ xs ↔ valid x

/-- Reused for the two key sets in S-Group and S-LiftAgg. -/
def additions {α : Type} [DecidableEq α] (keys needed : Finset α) := needed \ keys

theorem additions_least {α : Type} [DecidableEq α] (keys needed extra : Finset α) :
    needed ⊆ keys ∪ extra ↔ additions keys needed ⊆ extra := by
  simp only [Finset.subset_iff, additions, Finset.mem_union, Finset.mem_sdiff]
  grind

/- S-Group. Already resolved column identities from SELECT and HAVING. -/
namespace Group
abbrev Attr := Nat × String
structure Block where
  projection : Finset Attr
  having : Finset Attr
  keys : Finset Attr
  hasAgg : Bool

def holds (q : Block) (c : Attr) : Prop :=
  (q.hasAgg = true ∨ q.keys ≠ ∅) → (c ∈ q.projection ∨ c ∈ q.having) → c ∈ q.keys

def add (q : Block) (k : Attr) : Block := {q with keys := insert k q.keys}

def options (q : Block) : Finset Attr :=
  if q.hasAgg = true ∨ q.keys ≠ ∅ then additions q.keys (q.projection ∪ q.having) else ∅

/-- Each missing attribute has exactly one single-key repair. -/
theorem exact (q : Block) (c : Attr) :
    Exact ((options q).filter (· = c)) (fun k => ¬ holds q c ∧ holds (add q k) c) := by
  intro k
  by_cases a : q.hasAgg = true ∨ q.keys ≠ ∅
  · simp [options, additions, a, holds, add, eq_comm (a := k)]
    grind
  · simp [options, holds, a]

/-- A step leaves precisely the other missing keys, also for repeated reads. -/
theorem remaining (q : Block) (k : Attr) (hk : k ∈ options q) :
    options (add q k) = (options q).erase k := by
  have h : q.hasAgg = true ∨ q.keys ≠ ∅ := by
    by_contra hn
    simp [options, hn] at hk
  ext x
  simp [options, additions, add, h]
  grind

end Group

/- S-Type. A signature is split at one diagnosed operand. The two lists
record the ordered types before and after it. Templates are site-specific. -/
namespace Types
structure Sig where
  op : String
  ty : String
  rest : List String × List String
  deriving DecidableEq, Repr

/-- The template id fixes the actual substitution, including any literals.
Only its operator and surrounding argument types are used for lookup. -/
structure Template where
  id : String
  op : String
  rest : List String × List String
  deriving DecidableEq, Repr

structure Dialect where
  accepted : Finset Sig
  casts : Finset String
  replacements : Finset Template

inductive Edit
  | cast (ty : String)
  | replace (rule : Template)
  deriving DecidableEq, Repr

def apply (s : Sig) : Edit → Sig
  | .cast t => {s with ty := t}
  | .replace r => {s with op := r.op, rest := r.rest}

def permitted (d : Dialect) : Edit → Prop
  | .cast t => t ∈ d.casts
  | .replace f => f ∈ d.replacements

/-- A cast preserves all other arguments. A declared substitution keeps
the designated input and supplies the template's own surrounding arguments. -/
def options (d : Dialect) (s : Sig) : Finset Edit :=
  if s ∈ d.accepted then ∅ else
  let same := d.accepted.filter (fun t => t.rest = s.rest)
  let casts := same.filter (fun t => t.op = s.op ∧ t.ty ∈ d.casts)
  let shapes := (d.accepted.filter (fun t => t.ty = s.ty)).image (fun t => (t.op, t.rest))
  let subs := d.replacements.filter (fun r : Template => (r.op, r.rest) ∈ shapes)
  casts.image (fun t => .cast t.ty) ∪ subs.image Edit.replace

theorem exact (d : Dialect) (s : Sig) :
    Exact (options d s) (fun e => s ∉ d.accepted ∧ permitted d e ∧ apply s e ∈ d.accepted) := by
  intro e
  by_cases h : s ∈ d.accepted
  · simp [options, h]
  cases e with
  | cast t =>
    simp [options, h, apply, permitted]
    constructor
    · rintro ⟨⟨f,u,r⟩, ⟨⟨hs,hr⟩,hf,hu⟩, ht⟩
      exact ⟨ht ▸ hu, by simpa [← hf, ← hr, ← ht] using hs⟩
    · rintro ⟨ht, hs⟩
      exact ⟨_, ⟨⟨hs, rfl⟩, rfl, ht⟩, rfl⟩
  | replace r =>
    simp [options, h, apply, permitted]
    intro _
    constructor
    · rintro ⟨⟨f,u,a⟩, ⟨hs,hu⟩, hf, ha⟩
      simpa [← hu, ← hf, ← ha] using hs
    · intro hs
      exact ⟨⟨r.op, s.ty, r.rest⟩, ⟨hs,rfl⟩, rfl, rfl⟩

end Types

/- S-LiftAgg. One occurrence OUT(C[IN(x)]), normalized into two query blocks.
The scalar context is a list of layers with their free column occurrences.
The names supplied to the generator are normalized in each namespace.
We keep the original support exactly, a sufficient case of preservation. -/
namespace Lift
open PostSQLFix.Contracts.Lift (Support Agg Col Nested Lifted)

inductive Mode | cte | subquery
  deriving DecidableEq, Repr

structure Body where
  src : Support
  inner : Agg × Col
  context : List (String × List Col)
  outer : Agg × String   -- outer aggregate and visible output label
  deriving DecidableEq, Repr

abbrev Names := String × String  -- name of the new source and its aggregate column

structure Plan where
  mode : Mode
  body : Body
  keys : Finset Col
  exposed : Finset Col   -- additional columns exported for the scalar context
  produces : Names
  reads : Names
  deriving DecidableEq

def free (b : Body) : Finset Col := (b.context.flatMap Prod.snd).toFinset

def build (b : Body) (g : Finset Col) (m : Mode) (n : Names) : Plan :=
  ⟨m, b, g ∪ additions g (free b), free b, n, n⟩

def available (b : Body) (n : Names) : Bool :=
  n.1 != "" && n.2 != "" && n.1 != b.src.leftTable && n.1 != b.src.rightTable &&
  decide (∀ c ∈ free b, c.name ≠ n.2)

def options (b : Body) (g : Finset Col) (pool : Finset Names) : Finset Plan :=
  let ok := pool.filter (fun n => available b n = true)
  ok.image (build b g .cte) ∪ ok.image (build b g .subquery)

/-- The outer query must read the actual export. Each original key and
each free attribute must be grouped. Only free attributes travel alongside IN(x). -/
def legal (b : Body) (g : Finset Col) (pool : Finset Names) (p : Plan) : Prop :=
  p.produces ∈ pool ∧ p.produces.1 ≠ "" ∧ p.produces.2 ≠ "" ∧
  p.produces.1 ≠ b.src.leftTable ∧ p.produces.1 ≠ b.src.rightTable ∧
  (∀ c ∈ p.exposed, c.name ≠ p.produces.2) ∧ p.reads = p.produces ∧ p.body = b ∧
  (∀ c, c ∈ p.keys ↔ c ∈ g ∨ c ∈ p.exposed) ∧
  (∀ c, c ∈ p.exposed ↔ ∃ layer ∈ b.context, c ∈ layer.2)

theorem exact (b : Body) (g : Finset Col) (pool : Finset Names) :
    Exact (options b g pool) (legal b g pool) := by
  intro p
  have fresh (n : Names) : available b n = true ↔
      n.1 ≠ "" ∧ n.2 ≠ "" ∧ n.1 ≠ b.src.leftTable ∧ n.1 ≠ b.src.rightTable ∧
      (∀ c ∈ free b, c.name ≠ n.2) := by
    simp [available, and_assoc]
  have cols (c : Col) : c ∈ free b ↔ ∃ layer ∈ b.context, c ∈ layer.2 := by
    simp [free]
  have keys : g ∪ additions g (free b) = g ∪ free b := by
    ext c
    simp [additions]
  simp only [options, Finset.mem_union, Finset.mem_image, Finset.mem_filter, fresh]
  constructor
  · rintro (⟨n,⟨hn,hs,ha,hl,hr,hf⟩,rfl⟩ | ⟨n,⟨hn,hs,ha,hl,hr,hf⟩,rfl⟩) <;>
      exact ⟨hn,hs,ha,hl,hr,hf,rfl,rfl,fun _ => by simp [build, keys],cols⟩
  · rintro ⟨hn,hs,ha,hl,hr,hf,hu,hb,hk,hc⟩
    have he : p.exposed = free b := Finset.ext fun c => (hc c).trans (cols c).symm
    have hg : p.keys = g ∪ p.exposed := Finset.ext fun c => (hk c).trans Finset.mem_union.symm
    have eq : build b g p.mode p.produces = p := by
      rw [build, keys, ← he, ← hg]
      cases p
      simp_all only
    cases h : p.mode with
    | cte => exact .inl ⟨p.produces, ⟨hn,hs,ha,hl,hr,he ▸ hf⟩, h ▸ eq⟩
    | subquery => exact .inr ⟨p.produces, ⟨hn,hs,ha,hl,hr,he ▸ hf⟩, h ▸ eq⟩

/- Recover the existing single-key, single-export contract when C is empty. -/
def bodyOf (q : Nested) : Body := ⟨q.src, (q.innerAgg,q.arg), [], (q.outerAgg,q.output)⟩

def view (t : Lifted) : Plan :=
  ⟨.cte, ⟨t.src,(t.innerAgg,t.arg),[],(t.outerAgg,t.output)⟩, {t.groupKey}, ∅,
    (t.cte,t.exportName), (t.fromName,t.useName)⟩

theorem direct (q : Nested) (t : Lifted) (pool : Finset Names) :
    view t ∈ options (bodyOf q) {q.groupKey} pool ↔
      (t.cte,t.exportName) ∈ pool ∧ PostSQLFix.Contracts.Lift.check q t = true := by
  rw [Lift.exact _ _ _ _, PostSQLFix.Contracts.Lift.Proofs.exactContract q t]
  simp [legal, view, bodyOf, Body.mk.injEq, PostSQLFix.Contracts.Lift.Legal]
  grind

end Lift

namespace Example
open PostSQLFix.Contracts.Lift (Col sample good dropped after catalog)
open Types Lift

def g : Group.Block := ⟨{(0,"dept")}, {(0,"dept"),(0,"region")}, ∅, true⟩
theorem grouping :
    Group.options g = {(0,"dept"),(0,"region")} ∧
    Group.options (Group.add g (0,"dept")) = {(0,"region")} ∧
    Group.options {g with hasAgg := false} = ∅ ∧
    Group.options {g with hasAgg := false, keys := {(0,"dept")}} = {(0,"region")} := by
  decide

-- Illustrative signature tables, not a complete dialect catalogue.
def round2 : Sig := ⟨"ROUND","float",([],["int"])⟩
def nums : Dialect := ⟨{⟨"ROUND","float",([],[])⟩,⟨"ROUND","numeric",([],["int"])⟩},
  {"numeric","text"}, ∅⟩
def a : Template := ⟨"format-A","format",(["text"],[])⟩
def b : Template := ⟨"format-B","format",(["text"],[])⟩
def fmt : Dialect := ⟨{⟨"format","date",(["text"],[])⟩}, ∅, {a,b}⟩
theorem typing :
    Types.options nums round2 = {.cast "numeric"} ∧
    Types.options nums {round2 with rest := ([],[])} = ∅ ∧
    Types.options {nums with casts := ∅} round2 = ∅ ∧
    Types.options fmt ⟨"extract","date",([],[])⟩ = {.replace a,.replace b} := by
  decide

-- AVG(COUNT(amount) + fee). The outer expression needs the fee slot.
def fee : Col := ⟨.left,"fee"⟩
def agg : Body := {bodyOf sample with inner := (.count,sample.arg), context := [("+",[fee])]}
def names : Names := ("per_account","n")
def lifted := build agg {sample.groupKey} .cte names
def plans := Lift.options agg {sample.groupKey} {names,("orders","n"),("q","fee")}
theorem lifting :
    plans = {lifted, {lifted with mode := .subquery}} ∧
    lifted.keys = {sample.groupKey,fee} ∧
    {lifted with exposed := ∅} ∉ plans ∧
    {lifted with reads := ("per_account","other")} ∉ plans ∧
    {lifted with keys := {sample.groupKey}} ∉ plans := by
  decide

-- Give the frozen example its missing input column to isolate preservation.
def db (t : String) := if t = "orders" then "acct_id" :: catalog t else catalog t

/-- Both results are clean in the frozen fragment. Only one retains WHERE. -/
theorem weak_check :
    after db good = ∅ ∧ after db dropped = ∅ ∧
    view good ∈ Lift.options (bodyOf sample) {sample.groupKey} {("per_acct","subtotal")} ∧
    view dropped ∉ Lift.options (bodyOf sample) {sample.groupKey} {("per_acct","subtotal")} := by
  decide
end Example

#check additions_least
#check Group.exact
#check Group.remaining
#check Types.exact
#check Lift.exact
#check Lift.direct
#check Example.grouping
#check Example.typing
#check Example.lifting
#check Example.weak_check
#print axioms additions_least
#print axioms Group.exact
#print axioms Group.remaining
#print axioms Types.exact
#print axioms Lift.exact
#print axioms Lift.direct
#print axioms Example.grouping
#print axioms Example.typing
#print axioms Example.lifting
#print axioms Example.weak_check

end PostSQLFix.PropertyOptions
