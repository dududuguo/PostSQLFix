import Suite.Boundary
import Solution
set_option autoImplicit false
namespace Suite.V1

def ref (r : Bridge.Ref) : Ref := ⟨r.role,r.col⟩
def edge (e : Bridge.Edge) : Edge := ⟨ref e.lhs,ref e.rhs⟩
def level (db : Bridge.Catalog) (ss : List Bridge.Source) : Level :=
  ss.map fun s => ⟨s.role,(db.filter (·.table == s.table)).flatMap Bridge.Relation.columns,s.table⟩
def slots (q t : Bridge.Query) : List Change :=
  (Bridge.pairs q t).map fun (r,s) => ⟨ref r,ref s⟩
def links (q t : Bridge.Query) : List Link :=
  (q.joins.zip t.joins).zipIdx.flatMap fun ((a,b),i) =>
    (a.terms.zip b.terms).zipIdx.map fun ((x,y),j) =>
      ⟨0,i,[toString i,toString j,"left"],[toString i,toString j,"right"],
       (Bridge.scopeAt q i).map Bridge.Source.role,a.src.role,edge x,edge y⟩
def packet (db : Bridge.Catalog) (q t : Bridge.Query) : Request :=
  ⟨level db (Bridge.sources q), links q t, slots q t⟩
def named (ss : List Bridge.Source) : Prop := ∀ s ∈ ss, s.role ≠ ""
def guard (db : Bridge.Catalog) (q t : Bridge.Query) :=
  Bridge.wellFormed db q && Bridge.inScope q && Bridge.inScope t
def checked (db : Bridge.Catalog) (gs : Bridge.Grants) (q t : Bridge.Query) :=
  Bridge.current gs q t && guard db q t && (boundary (packet db q t)).isNone

/-- The V1 solution is an imported theorem, not a premise supplied by a caller. -/
theorem previous : Bridge.Targets := Bridge.Solution.all
#print axioms previous

structure Targets : Prop where
  binding : ∀ db ss r, named ss →
    localBound (level db ss) (ref r) = Bridge.binds db ss r
  unchanged : ∀ r s, ref r = ref s ↔ r = s
  visible : ∀ ss name, name ∈ ss.map Bridge.Source.role ↔ Bridge.Visible ss name
  single : ∀ l a e f, named l →
    (edgeVeto ⟨0,0,[],[],l.map Bridge.Source.role,a,edge e,edge f⟩ = none ↔
      Bridge.EdgeRel l a e f)
  pointwise : ∀ db q t, named (Bridge.sources q) →
    (firstVeto (editVeto (level db (Bridge.sources q))) (slots q t) = none ↔
      ∀ r s, Bridge.Occurs q t r s → r ≠ s →
        ¬ Bridge.Bound db (Bridge.sources q) r ∧ Bridge.Bound db (Bridge.sources q) s)
  graph : ∀ q t, named (Bridge.sources q) → Bridge.Shape q t →
    (firstVeto edgeVeto (links q t) = none ↔ Bridge.JoinRel q t)
  agreement : ∀ db gs q t, named (Bridge.sources q) →
    checked db gs q t = Bridge.strict db gs q t
  p2 : ∀ db gs q t, named (Bridge.sources q) → checked db gs q t →
    Bridge.Plan db gs q t (Bridge.edits q t)
  descent : ∀ db gs q t, named (Bridge.sources q) → checked db gs q t → q ≠ t →
    (Bridge.active db t).card < (Bridge.active db q).card
  noAuthority : ∀ db gs q t, checked db gs q t → Bridge.current gs q t
  emptyExtension : ∀ db gs q t snap, named (Bridge.sources q) →
    (Bridge.current gs q t && guard db q t && extended snap [] (packet db q t)) =
      Bridge.strict db gs q t
  preservesLegacy : ∀ db gs q t snap ps, named (Bridge.sources q) →
    Bridge.strict db gs q t → extended snap ps (packet db q t)

end Suite.V1
