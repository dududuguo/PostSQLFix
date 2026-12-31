import Origins
import Adapter
set_option autoImplicit false
namespace P0
open Eval Spec

/-- Wire format for this fragment. Block numbers are lexical positions.
    Wrapping changes the physical path but preserves the lexical position. -/
def path (q : Query) (i : Nat) : Adapter.Path :=
  ("block",some i) :: ((q[i]?.map Block.layers).getD []).map (fun l =>
    (match l with | .cte => "with" | .derived => "from", none))
def frame (q : Query) (f : Frame) : Adapter.Frame × Bool :=
  (⟨⟨path q f.2, f.1.sources.map (fun d => (d.binder,.base d.table))⟩,
    f.1.sources.map Source.binder⟩, openOuter f.1)
def wire (q : Query) (x : Site) : Adapter.Pipeline.Site :=
  ⟨path q x.reader,x.ref.qualifier,x.ref.field,(chain q x.reader).map (frame q),none⟩
abbrev Raw := Adapter.Key
def raw (q : Query) (x : Site) : Raw := Adapter.Pipeline.extract (wire q x)
def expected (q : Query) (x : Site) (h : Hit) : Raw :=
  .binding (.bound (path q x.reader) (path q h.owner) (.physical h.source.table h.offset) x.ref.field)

abbrev Link := Raw × Raw
structure Evidence where
  previous : List Raw
  proposed : List Raw
  links : List Link
  deriving Repr, DecidableEq

namespace Spec
def Reported (db : Catalog) (q : Query) (k : Raw) :=
  ∃ x f, At db q x f ∧ k = raw q x
/-- Total relation on surviving obligations. Reflexive carries are explicit too.
    Endpoints are relative to their respective queries, never a global alias map. -/
def Required (db : Catalog) (q t : Query) (p : Link) :=
  ∃ x y, SameFault db q x t y ∧ raw q x = p.1 ∧ raw t y = p.2
def Faithful (db : Catalog) (q t : Query) (e : Evidence) :=
  (∀ k, k ∈ e.previous ↔ Reported db q k) ∧
  (∀ k, k ∈ e.proposed ↔ Reported db t k) ∧
  (∀ p, p ∈ e.links ↔ Required db q t p)
end Spec

namespace Eval
def rows (db : Catalog) (q : Query) : List (Raw × Fault) :=
  (sites q).filterMap fun x => (broken db q x).map fun f => (raw q x, f)
def connect (a b : List (Raw × Fault)) : List Link :=
  a.flatMap fun x => b.filterMap fun y => if x.2 == y.2 then some (x.1,y.1) else none
def evidence (db : Catalog) (q t : Query) : Evidence :=
  let a := rows db q
  let b := rows db t
  ⟨(a.map Prod.fst).eraseDups,(b.map Prod.fst).eraseDups,(connect a b).eraseDups⟩
def sameSet {α : Type} [DecidableEq α] (a b : List α) :=
  a.all (fun k => b.contains k) && b.all (fun k => a.contains k)
def verify (db : Catalog) (q t : Query) (e : Evidence) :=
  let z := evidence db q t
  sameSet e.previous z.previous && sameSet e.proposed z.proposed && sameSet e.links z.links
end Eval

structure MigrationTargets : Prop where
  wireExact : ∀ db q x h, supported db q = true → x ∈ sites q → find q x = some h →
    raw q x = expected q x h
  rawReflects : ∀ db q x y f g, supported db q = true → At db q x f → At db q y g →
    (raw q x = raw q y ↔ f = g)
  rowMeaning : ∀ db q k f, (k,f) ∈ rows db q ↔ ∃ x, At db q x f ∧ k = raw q x
  synth : ∀ db q t, Faithful db q t (evidence db q t)
  checkIff : ∀ db q t e, verify db q t e = true ↔ Faithful db q t e
  pairIff : ∀ db q t e x y f g, supported db q = true → supported db t = true →
    verify db q t e = true → At db q x f → At db t y g →
    ((raw q x, raw t y) ∈ e.links ↔ f = g)
  noOmission : ∀ db q t e x y, SameFault db q x t y →
    (raw q x,raw t y) ∉ e.links → verify db q t e = false
  noForeign : ∀ db q t e p, p ∈ e.links → ¬Required db q t p → verify db q t e = false
  noCollapse : ∀ db q t e k u v, supported db q = true → supported db t = true →
    verify db q t e = true → (k,u) ∈ e.links → (k,v) ∈ e.links → u = v
  noFusion : ∀ db q t e k u v, supported db q = true → supported db t = true →
    verify db q t e = true → (u,k) ∈ e.links → (v,k) ∈ e.links → u = v
  transpose : ∀ db q t k h,
    (k,h) ∈ (evidence db q t).links ↔ (h,k) ∈ (evidence db t q).links
  compose : ∀ db q t u k h j, supported db t = true →
    (k,h) ∈ (evidence db q t).links → (h,j) ∈ (evidence db t u).links →
    (k,j) ∈ (evidence db q u).links
  rawCount : ∀ db q t, supported db q = true →
    (evidence db q t).previous.length = (active db q).length
  exactDelta : ∀ db q t, supported db q = true → supported db t = true →
    (evidence db q t).links.length =
      ((active db q).filter fun f => (active db t).contains f).length
  inputOrder : ∀ db q t e, verify db q t e = true →
    ∀ (a b : List Raw) (c : List Link), a.Perm e.previous → b.Perm e.proposed → c.Perm e.links →
      verify db q t ⟨a,b,c⟩ = true
end P0
