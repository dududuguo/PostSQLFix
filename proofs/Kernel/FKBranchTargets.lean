import ScopeCTE.Scope
import PostSQLFix.Frame

/-! Open engineering targets, outside SPEC.sha256. No changes to the paper kernel.

Inputs are normalized, stable source occurrences. For a comma join the adapter
must start a new chain. We do not infer FK metadata or SQL equivalence here.
The ordered block contains the first FROM role followed by the joined roles.
A cut counts roles already visible. An ON site includes its right operand.
-/
set_option autoImplicit false
namespace PostSQLFix.FKBranch
open ScopeCTE.Scope

/-- Plain, unmerged exports only. USING, NATURAL and output aliases are excluded. -/
def providers (b : Block) (c : String) : List Nat :=
  b.flatMap fun (_,s) => List.replicate (s.columns.count c) s.role

/-- Keep multiplicity: a repeated label is not a unique provider. -/
def nearest (c : String) : Context → List Nat
  | [] => []
  | b :: rest => if (providers b c).isEmpty then nearest c rest else providers b c

def BareLocal : Prop := ∀ inner old added tail outer c,
  nearest c inner ≠ [] →
  nearest c (inner ++ (old ++ added ++ tail) :: outer) =
    nearest c (inner ++ (old ++ tail) :: outer)

def BareUnaffected : Prop := ∀ inner old added tail outer c,
  providers added c = [] →
  nearest c (inner ++ (old ++ added ++ tail) :: outer) =
    nearest c (inner ++ (old ++ tail) :: outer)

/-- Inserting a provider into a silent block captures a formerly outer read. -/
def BareCapture : Prop := ∀ inner old added tail outer c i j,
  nearest c inner = [] → providers (old ++ tail) c = [] →
  providers added c = [j] → nearest c outer = [i] → i ≠ j →
  nearest c (inner ++ (old ++ tail) :: outer) = [i] ∧
  nearest c (inner ++ (old ++ added ++ tail) :: outer) = [j] ∧
  nearest c (inner ++ (old ++ tail) :: outer) ≠
    nearest c (inner ++ (old ++ added ++ tail) :: outer)

structure Site where
  block : Block
  before : Nat
  through : Nat
  extra : Block
  deriving DecidableEq, Repr

def Site.old (s : Site) := s.block.take s.through
def Site.chain (s : Site) :=
  s.block.take s.before ++ s.extra ++ s.block.drop s.before
def Site.now (s : Site) :=
  s.chain.take (if s.before < s.through then s.through + s.extra.length else s.through)
def Site.valid (s : Site) : Prop := s.before ≤ s.block.length ∧ s.through ≤ s.block.length

def OnCut : Prop := ∀ s : Site, s.valid →
  (s.before < s.through →
    s.now = s.block.take s.before ++ s.extra ++ (s.old.drop s.before)) ∧
  (s.through ≤ s.before → s.now = s.old)

def OnFresh : Prop := ∀ (s : Site) inner outer a c, s.valid → hits s.extra a = [] →
  resolve a c (inner ++ s.now :: outer) = resolve a c (inner ++ s.old :: outer)

/-- An earlier or adjacent ON cannot see the new role. A later one must
see the new export. The old site has no outer binder for this fresh name. -/
def OnExact : Prop := ∀ (s : Site) a c r,
  s.valid → hits s.block a = [] → hits s.extra a = [(a,r)] → r.columns.count c = 1 →
  (resolve a c [s.now] = .bound r.role c ↔ s.before < s.through)

/-- A qualifier which resolves in a closer block stays there even if
an enclosing query block introduces the very same alias. -/
def InnerWins : Prop := ∀ inner b outer a c s i,
  resolve a c inner = .bound i c →
  resolve a c (inner ++ ((a,s) :: b) :: outer) = .bound i c

/-!
Disjoint query blocks. The adapter assigns one address to each block and
excludes ancestor/descendant edits, shared exports and correlated writes.
A ticket is a checked path from the old catalog, not a model-supplied string.
The body keeps the spelling of every use as well as a protected payload.
-/
abbrev Ref := String × String
structure Body where
  chain : Block
  refs : List Ref
  payload : List String
  deriving DecidableEq, Repr

structure Ticket where
  address : Nat
  cut : Nat
  path : Block
  src : Ref
  dst : Ref
  deriving DecidableEq, Repr

abbrev Query := Nat → Body
abbrev Catalog := Nat → List Ticket

def rewrite (b : Body) (t : Ticket) : Body :=
  { b with
    chain := b.chain.take t.cut ++ t.path ++ b.chain.drop t.cut
    refs := b.refs.map (fun r => if r = t.src then t.dst else r) }

def install (q : Query) (t : Ticket) : Query := fun n =>
  if n = t.address then rewrite (q n) t else q n

def batch (q : Query) (ts : List Ticket) := ts.foldl install q

def UserGrant (catalog : Catalog) (q : Query) (t : Ticket) : Prop :=
  let b := q t.address
  t ∈ catalog t.address ∧ t.path ≠ [] ∧ 0 < t.cut ∧ t.cut ≤ b.chain.length ∧
  t.src ∈ b.refs ∧ t.src ≠ t.dst ∧
  (∃ i, resolve t.src.1 t.src.2 [b.chain] = .missing i) ∧
  (∃ j, resolve t.dst.1 t.dst.2 [(rewrite b t).chain] = .bound j t.dst.2)

def Legal (catalog : Catalog) (q : Query) (ts : List Ticket) : Prop :=
  ts ≠ [] ∧ (ts.map Ticket.address).Nodup ∧ ∀ t ∈ ts, UserGrant catalog q t

def blocks (catalog : Catalog) : Slots Query Ticket Nat Body where
  read q n := q n
  allowed _ t n := n = t.address
  writes q t n b := n = t.address ∧ b = rewrite (q t.address) t
  applicable q t := UserGrant catalog q t
  post q u t := u t.address = rewrite (q t.address) t ∧
                (u t.address).payload = (q t.address).payload

def Independent : Prop := ∀ (q : Query) (t u : Ticket), t.address ≠ u.address →
  install (install q t) u = install (install q u) t

def Confluence : Prop := ∀ catalog q ts us, Legal catalog q ts → ts.Perm us →
  Legal catalog q us ∧ batch q ts = batch q us

def Frame : Prop := ∀ catalog q ts, Legal catalog q ts →
  SlotPlan (blocks catalog) q (batch q ts) ts.toFinset ∧
  ∀ n, (batch q ts n).payload = (q n).payload

/-- A complete candidate with exactly the certified writes is uniquely
determined. In particular an additional JOIN in an undiagnosed block fails. -/
def ExactCandidate : Prop := ∀ catalog q ts u, Legal catalog q ts →
  (SlotPlan (blocks catalog) q u ts.toFinset ↔ u = batch q ts)

def PrefixGrant : Prop := ∀ catalog q xs t ys, Legal catalog q (xs ++ t :: ys) →
  UserGrant catalog (batch q xs) t ∧ (batch q xs) t.address = q t.address

def x : Block := [("x", ⟨10,["id"]⟩)]
def y : Block := [("y", ⟨11,["id","label"]⟩)]
def z : Block := [("z", ⟨12,["owner"]⟩)]
def sample : Query := fun _ => ⟨x ++ z,[("x","label"),("x","id")],["WHERE x.id > 1"]⟩
def ticket (n : Nat) : Ticket := ⟨n,1,y,("x","label"),("y","label")⟩
def catalog0 : Catalog := fun n => [ticket n]
def pair := [ticket 2, ticket 4]

def Witnesses : Prop :=
  Legal catalog0 sample pair ∧
  ¬Legal catalog0 sample [ticket 2,ticket 2] ∧
  (batch sample pair 2).refs = [("y","label"),("x","id")] ∧
  batch sample pair 3 = sample 3 ∧
  ¬SlotPlan (blocks catalog0) sample (install (batch sample pair) (ticket 3)) pair.toFinset ∧
  nearest "id" [x,y] = [10] ∧ nearest "id" [x ++ y] = [10,11] ∧
  nearest "id" [z,x] = [10] ∧ nearest "id" [z ++ y,x] = [11] ∧
  resolve "y" "label" [(Site.mk (x ++ z) 1 1 y).now] = .absent ∧
  resolve "y" "label" [(Site.mk (x ++ z) 1 2 y).now] = .bound 11 "label"

#guard (batch sample pair 4).chain == x ++ y ++ z
#guard (batch sample pair 3) == sample 3
#guard nearest "id" [x,x ++ y] == [10]
#guard nearest "id" [z ++ y,x] == [11]
#guard resolve "y" "label" [(Site.mk (x ++ z) 1 1 y).now] == .absent
#guard resolve "y" "label" [(Site.mk (x ++ z) 1 2 y).now] == .bound 11 "label"

def Targets : Prop :=
  BareLocal ∧ BareUnaffected ∧ BareCapture ∧ OnCut ∧ OnFresh ∧ OnExact ∧
  InnerWins ∧ Independent ∧ Confluence ∧ Frame ∧ ExactCandidate ∧ PrefixGrant ∧ Witnesses

end PostSQLFix.FKBranch
