import FirstBinding
import AbstractWork.Comp
import IdentityWork.TextProof
set_option autoImplicit false

namespace AbstractWork.Bind
open AbstractAC AbstractAC.PlanSpec AbstractAC.FirstBinding P0 P0.Spec

def hdr (b : Block) : Header := (b.correlated,b.skeleton,b.refs.length,b.sources.map Source.table)
def bdy (b : Block) : Body := (b.layers,b.sources,b.refs)

theorem read_header (q : Query) : FirstBinding.read q .header = .header (q.map hdr) := rfl
theorem read_body (q : Query) : FirstBinding.read q .body = .body (q.map bdy) := rfl

theorem block_ext (a b : Block) (h1 : hdr a = hdr b) (h2 : bdy a = bdy b) : a = b := by
  obtain ⟨c1, l1, s1, r1, k1⟩ := a
  obtain ⟨c2, l2, s2, r2, k2⟩ := b
  simp only [hdr, bdy, Prod.mk.injEq] at h1 h2
  obtain ⟨e1, e2, _, _⟩ := h1
  obtain ⟨e3, e4, e5⟩ := h2
  subst e1 e2 e3 e4 e5
  rfl

theorem map_inj2 : ∀ x y : Query, x.map hdr = y.map hdr → x.map bdy = y.map bdy → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: x, b :: y, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    rw [block_ext a b h1.1 h2.1, map_inj2 x y h1.2 h2.2]

theorem zip_map_eq {α β : Type} (g : α → β) : ∀ (q t : List α), q.map g = t.map g →
    ∀ x y, (x,y) ∈ q.zip t → g x = g y
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | a :: q, b :: t, e, x, y, h => by
    simp only [List.map_cons, List.cons.injEq] at e
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact e.1
    · exact zip_map_eq g q t e.2 x y h

theorem header_iff (q t : Query) : q.map hdr = t.map hdr ↔ Paired Preserved q t := by
  constructor
  · intro h
    refine ⟨by simpa using congrArg List.length h, ?_⟩
    intro x y hm
    have := zip_map_eq hdr q t h x y hm
    simp only [hdr, Prod.mk.injEq] at this
    obtain ⟨e1, e2, e3, e4⟩ := this
    exact ⟨e2, e1, e3, e4⟩
  · intro h
    apply P0.Work.fixed_map h
    intro a b ⟨e1, e2, e3, e4⟩
    simp [hdr, e1, e2, e3, e4]

theorem reads_of_sites {db : Catalog} {q : Query} (hq : Supported db q) {x : Site}
    (hx : x ∈ sites q) : ∃ r, Reads q x r :=
  (hq.2.2 x ((P0.Work.mem_sites q x).1 hx)).2

theorem referent_some {q : Query} {x : Site} {r : Role} (h : Reads q x r) :
    Eval.referent q x = some r := (P0.Work.referent_iff q x r).2 h

section Laws
variable (d : AC.SQL.Driver)

theorem separates : ∀ x y, (∀ l, (policy d).read x l = (policy d).read y l) → x = y := by
  intro x y h
  have h1 := h .header
  have h2 := h .body
  change FirstBinding.read x .header = FirstBinding.read y .header at h1
  change FirstBinding.read x .body = FirstBinding.read y .body at h2
  rw [read_header, read_header, Value.header.injEq] at h1
  rw [read_body, read_body, Value.body.injEq] at h2
  exact map_inj2 x y h1 h2

theorem diff : ∀ x y l, l ∈ (checks d).changes x y ↔ (policy d).read x l ≠ (policy d).read y l := by
  intro x y l
  show l ∈ [Place.header,.body].filter (fun l => FirstBinding.read x l != FirstBinding.read y l) ↔
    FirstBinding.read x l ≠ FirstBinding.read y l
  cases l <;> simp

theorem menu : ∀ q r, (checks d).granted q r = true ↔ (policy d).grant q r :=
  fun q _ => P0.Work.supported_iff d.db q

theorem mask : ∀ q r l, (checks d).writes q r l = true ↔ (policy d).writable q r l := by
  intro q r l
  show (l == Place.body) = true ↔ l = Place.body
  simp

theorem pair_all {P : Site → Site → Prop} {b : Site → Site → Bool} (xs ys : List Site)
    (h : ∀ x y, (x,y) ∈ xs.zip ys → (b x y = true ↔ P x y)) :
    ((xs.zip ys).all (fun p => b p.1 p.2)) = true ↔ ∀ x y, (x,y) ∈ xs.zip ys → P x y := by
  rw [List.all_eq_true]
  constructor
  · intro H x y hm
    exact (h x y hm).1 (H (x,y) hm)
  · intro H p hm
    exact (h p.1 p.2 hm).2 (H p.1 p.2 hm)

theorem action : ∀ x r y, (checks d).applyOK x r y = true ↔ (policy d).effect x r y := by
  intro q r t
  show (Eval.supported d.db q && Eval.supported d.db t &&
      (sites q).length == (sites t).length &&
      ((sites q).zip (sites t)).all (fun p => Eval.referent q p.1 == Eval.referent t p.2)) = true ↔
    Supported d.db q ∧ Supported d.db t ∧
      Paired (fun x y => ∃ r, Reads q x r ∧ Reads t y r) (sites q) (sites t)
  simp only [Bool.and_eq_true, P0.Work.supported_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hq, ht⟩, hl⟩, ha⟩
    refine ⟨hq, ht, hl, ?_⟩
    intro x y hm
    have := (List.all_eq_true.1 ha) (x,y) hm
    simp only [beq_iff_eq] at this
    obtain ⟨r, hr⟩ := reads_of_sites hq (List.of_mem_zip hm).1
    rw [referent_some hr] at this
    exact ⟨r, hr, (P0.Work.referent_iff t y r).1 this.symm⟩
  · rintro ⟨hq, ht, hl, ha⟩
    refine ⟨⟨⟨hq, ht⟩, hl⟩, ?_⟩
    apply List.all_eq_true.2
    intro p hm
    obtain ⟨r, h1, h2⟩ := ha p.1 p.2 hm
    simp [referent_some h1, referent_some h2]

theorem post : ∀ x r y, (checks d).holds x r y = true ↔ (policy d).keep x r y := by
  intro q r t
  show (Eval.supported d.db q && Eval.supported d.db t &&
      (sites q).length == (sites t).length &&
      ((sites q).zip (sites t)).all (fun p => (Eval.broken d.db q p.1).isSome ||
        (p.1.ref.field == p.2.ref.field && Eval.referent q p.1 == Eval.referent t p.2))) = true ↔
    Supported d.db q ∧ Supported d.db t ∧
      Paired (fun x y => ∀ r, Reads q x r → ¬Missing d.db r x.ref.field →
        Reads t y r ∧ y.ref.field = x.ref.field) (sites q) (sites t)
  simp only [Bool.and_eq_true, P0.Work.supported_iff, beq_iff_eq]
  have pt : Supported d.db q → ∀ x y, (x,y) ∈ (sites q).zip (sites t) →
      (((Eval.broken d.db q x).isSome ||
        (x.ref.field == y.ref.field && Eval.referent q x == Eval.referent t y)) = true ↔
      ∀ r, Reads q x r → ¬Missing d.db r x.ref.field → Reads t y r ∧ y.ref.field = x.ref.field) := by
    intro hq x y hm
    obtain ⟨r0, hr0⟩ := reads_of_sites hq (List.of_mem_zip hm).1
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, P0.Work.broken_isSome hr0,
      referent_some hr0]
    rw [eq_comm (a := some r0), P0.Work.referent_iff]
    constructor
    · rintro (hm | ⟨hf, ht⟩) r hr hn
      · cases P0.Work.reads_unique q x _ _ hr0 hr
        exact absurd hm hn
      · cases P0.Work.reads_unique q x _ _ hr0 hr
        exact ⟨ht, hf.symm⟩
    · intro H
      by_cases hm : Missing d.db r0 x.ref.field
      · exact Or.inl hm
      · obtain ⟨h1, h2⟩ := H r0 hr0 hm
        exact Or.inr ⟨h2.symm, h1⟩
  constructor
  · rintro ⟨⟨⟨hq, ht⟩, hl⟩, ha⟩
    exact ⟨hq, ht, hl, (pair_all _ _ (pt hq)).1 ha⟩
  · rintro ⟨hq, ht, hl, ha⟩
    exact ⟨⟨⟨hq, ht⟩, hl⟩, (pair_all _ _ (pt hq)).2 ha⟩

theorem rules : RuleLaws (policy d) (checks d) :=
  ⟨separates d, diff d, menu d, mask d, action d, post d⟩

end Laws

theorem legal_single {Q R L V : Type} (s : Contract Q R L V) (q t : Q) (a : Atom Q R) :
    Legal s q t [a] ↔ a.after = t ∧ AbstractWork.Comp.Step s q q a := by
  rw [AbstractWork.Comp.legal_iff]
  have e : ([a] : Plan Q R) = [] ++ [a] := rfl
  rw [e, AbstractWork.Comp.local_snoc, AbstractWork.Comp.survives_snoc,
    AbstractWork.Comp.last_snoc]
  constructor
  · rintro ⟨_, h1, ⟨_, h2⟩, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by simp, h1, ⟨fun front b rest e => by simp at e, h2⟩,
      ⟨fun front b middle c rest e => by simp at e, fun front b middle e => by simp at e⟩⟩

theorem writable_iff (q t : Query) :
    (∀ l, FirstBinding.read q l ≠ FirstBinding.read t l → l = Place.body) ↔
      q.map hdr = t.map hdr := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have := h .header (by rw [read_header, read_header]; intro e; exact hn (Value.header.inj e))
    cases this
  · intro h l hl
    cases l with
    | header => exact absurd (by rw [read_header, read_header, h]) hl
    | body => rfl

theorem frame (d : AC.SQL.Driver) (q : Query) (a : Offer) (hq : Supported d.db q)
    (ht : Supported d.db a.target) :
    (PlanSpec.Legal (policy d) q a.target ((binding d).plan q a) ↔ FrameOK d.db q a.target) := by
  show Legal (policy d) q a.target [⟨.bind,a.target⟩] ↔ _
  rw [legal_single]
  unfold AbstractWork.Comp.Step FrameOK
  show (a.target = a.target ∧ Supported d.db q ∧
      (Supported d.db q ∧ Supported d.db a.target ∧
        Paired (fun x y => ∃ r, Reads q x r ∧ Reads a.target y r) (sites q) (sites a.target)) ∧
      (∀ l, FirstBinding.read q l ≠ FirstBinding.read a.target l → l = Place.body) ∧
      (Supported d.db q ∧ Supported d.db a.target ∧
        Paired (fun x y => ∀ r, Reads q x r → ¬Missing d.db r x.ref.field →
          Reads a.target y r ∧ y.ref.field = x.ref.field) (sites q) (sites a.target))) ↔ _
  constructor
  · rintro ⟨_, _, ⟨_, _, hlE, hE⟩, hw, ⟨_, _, _, hK⟩⟩
    refine ⟨(header_iff q a.target).1 ((writable_iff q a.target).1 hw), hlE, ?_⟩
    intro x y hm
    obtain ⟨r, h1, h2⟩ := hE x y hm
    exact ⟨r, h1, h2, fun hn => (hK x y hm r h1 hn).2⟩
  · rintro ⟨hP, hl, hF⟩
    refine ⟨rfl, hq, ⟨hq, ht, hl, fun x y hm => ?_⟩,
      (writable_iff _ _).2 ((header_iff _ _).2 hP), ⟨hq, ht, hl, fun x y hm r hr hn => ?_⟩⟩
    · obtain ⟨r, h1, h2, _⟩ := hF x y hm
      exact ⟨r, h1, h2⟩
    · obtain ⟨r', h1, h2, h3⟩ := hF x y hm
      cases P0.Work.reads_unique q x _ _ h1 hr
      exact ⟨h2, h3 hn⟩

theorem edit (d : AC.SQL.Driver) (q : Query) (a : Offer) (hq : Supported d.db q)
    (ht : Supported d.db a.target) :
    (AbstractAC.services (binding d)).edit q a = Eval.frameOK d.db q a.target := by
  show Check.plan (checks d) q a.target ((binding d).plan q a) = _
  rw [Bool.eq_iff_iff, AbstractWork.Comp.exact_plan (rules d), frame d q a hq ht,
    P0.Work.frame_iff d.db q a.target hq]

end AbstractWork.Bind
