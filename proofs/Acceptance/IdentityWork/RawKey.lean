import IdentityWork.OriginsProof
import Refinement
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem unpack_path (q : Query) (i : Nat) : Bridge.unpack (path q i) = some i := rfl

theorem path_inj {q t : Query} {i j : Nat} (h : path q i = path t j) : i = j := by
  have := congrArg Bridge.unpack h
  rw [unpack_path, unpack_path] at this
  exact Option.some.inj this

def entry (d : Source) : Adapter.Entry := (d.binder,.base d.table)

theorem slots_frame (q : Query) (b : Block) (i : Nat) :
    Adapter.Scope.slots (frame q (b,i)).1 = b.sources.map entry := by
  unfold Adapter.Scope.slots frame
  apply List.filter_eq_self.2
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.1 he
  exact decide_eq_true (List.mem_map.2 ⟨d,hd,rfl⟩)

theorem locate_split (p : Adapter.Path) (left right : List Source) (s : Source)
    (h : ∀ d ∈ left, d.binder ≠ s.binder) :
    Adapter.Bind.locate ⟨p,(left ++ s :: right).map entry⟩ s.binder =
      some (.physical s.table left.length) := by
  have h1 : ((left ++ s :: right).map entry).find? (fun e => decide (e.1 = s.binder)) =
      some (entry s) := by
    induction left with
    | nil => simp [entry]
    | cons a l ih =>
      have ha := h a (by simp)
      have := ih fun d hd => h d (by simp [hd])
      simp only [List.cons_append, List.map_cons, List.find?_cons]
      rw [show decide ((entry a).1 = s.binder) = false from decide_eq_false ha]
      exact this
  have h2 : ((left ++ s :: right).map entry).takeWhile (fun e => decide (e.1 ≠ s.binder)) =
      left.map entry := by
    clear h1
    induction left with
    | nil => simp [entry]
    | cons a l ih =>
      have ha := h a (by simp)
      have := ih fun d hd => h d (by simp [hd])
      simp only [List.cons_append, List.map_cons, List.takeWhile_cons]
      rw [show decide ((entry a).1 ≠ s.binder) = true from decide_eq_true ha]
      simp only [if_true, List.cons.injEq, true_and]
      exact this
  have h3 : (left.map entry).filter Adapter.Bind.physical = left.map entry := by
    apply List.filter_eq_self.2
    intro e he
    obtain ⟨d,_,rfl⟩ := List.mem_map.1 he
    rfl
  simp only [Adapter.Bind.locate, h1, h2, Option.map_some]
  simp only [entry, Adapter.Bind.role]
  rw [h3, List.length_map]

theorem key_local (q : Query) (r : Adapter.Path) (x : Ref) (b : Block) (i : Nat)
    (fs : List Adapter.Frame) (h : Hit) (hl : Local x b h) :
    Adapter.Bind.key r x.qualifier x.field ((frame q (b,i)).1 :: fs) =
      .bound r (path q i) (.physical h.source.table h.offset) x.field := by
  obtain ⟨left,right,hs,hj,hm,hn,_⟩ := hl
  have hne : ∀ d ∈ left, d.binder ≠ h.source.binder := by
    intro d hd he
    apply hn d (by simp [hd])
    rcases hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr (he.trans hm)
  have hloc : Adapter.Bind.locate (frame q (b,i)).1.block h.source.binder =
      some (.physical h.source.table h.offset) := by
    have := locate_split (path q i) left right h.source hne
    rw [← hs, ← hj] at this
    exact this
  have hp : (frame q (b,i)).1.block.path = path q i := rfl
  unfold Adapter.Bind.key
  simp only [slots_frame]
  have hnil : b.sources.map entry ≠ [] := by simp [hs]
  have hpick : Adapter.Bind.pick x.qualifier (b.sources.map entry) = some h.source.binder := by
    unfold Adapter.Bind.pick
    by_cases hq : x.qualifier = ""
    · have hemp : left ++ right = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro d hd; exact hn d hd (Or.inl hq)
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.1 hemp
      simp [hq, hs, entry]
    · rcases hm with hm | hm
      · exact absurd hm hq
      · simp [hq, hm]
  have hmem : h.source.binder ∈ (b.sources.map entry).map Prod.fst := by
    simp only [List.map_map, List.mem_map]
    exact ⟨h.source,by simp [hs],rfl⟩
  rw [if_neg hnil, hpick]
  simp only [hmem, if_true, hloc, hp]

theorem key_skip (q : Query) (r : Adapter.Path) (x : Ref) (b : Block) (i : Nat)
    (fs : List Adapter.Frame) (hn : ∀ d ∈ b.sources, ¬mentions x d) :
    Adapter.Bind.key r x.qualifier x.field ((frame q (b,i)).1 :: fs) =
      Adapter.Bind.key r x.qualifier x.field fs := by
  conv => lhs; unfold Adapter.Bind.key
  simp only [slots_frame]
  by_cases hnil : b.sources.map entry = []
  · rw [if_pos hnil]
  · rw [if_neg hnil]
    have hq : x.qualifier ≠ "" := by
      intro hq
      apply hnil
      rw [List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
      intro d hd; exact hn d hd (Or.inl hq)
    have hmem : x.qualifier ∉ (b.sources.map entry).map Prod.fst := by
      simp only [List.map_map, List.mem_map]
      rintro ⟨d,hd,e⟩; exact hn d hd (Or.inr e)
    simp only [Adapter.Bind.pick, hq, if_false, hmem]

theorem key_seek (q : Query) (r : Adapter.Path) (x : Ref) (fs : List Frame) (h : Hit)
    (hs : seek x fs = some h) :
    Adapter.Bind.key r x.qualifier x.field (Adapter.Scope.collect (fs.map (frame q))) =
      .bound r (path q h.owner) (.physical h.source.table h.offset) x.field := by
  induction fs with
  | nil => simp [seek] at hs
  | cons f fs ih =>
    obtain ⟨b,i⟩ := f
    have hc : Adapter.Scope.collect (((b,i)::fs).map (frame q)) = (frame q (b,i)).1 ::
        if openOuter b then Adapter.Scope.collect (fs.map (frame q)) else [] := rfl
    rw [hc]
    rcases (seek_cons _ _ _ _ _).1 hs with ⟨ho,hl⟩ | ⟨hn,ho,hs⟩
    · rw [key_local q r x b i _ h hl, ho]
    · rw [key_skip q r x b i _ hn, if_pos ho, ih hs]

theorem raw_expected (q : Query) (x : Site) (h : Hit) (e : find q x = some h) :
    raw q x = expected q x h := by
  unfold raw Adapter.Pipeline.extract Adapter.Identity.raw wire expected
  exact congrArg Adapter.Key.binding (key_seek q _ x.ref _ h e)

theorem at_hit {db : Catalog} {q : Query} {x : Site} {f : Fault} (h : At db q x f) :
    ∃ k, find q x = some k ∧ f = ⟨role x k,x.ref.field⟩ ∧ raw q x = expected q x k := by
  obtain ⟨_,hr,hf,_⟩ := h
  rw [← referent_iff] at hr
  simp only [referent, Option.map_eq_some_iff] at hr
  obtain ⟨k,hk,e⟩ := hr
  refine ⟨k,hk,?_,raw_expected q x k hk⟩
  cases f; simp_all

theorem decode_expected (q : Query) (x : Site) (k : Hit) (h : find q x = some k) :
    Bridge.decode q (expected q x k) = some ⟨role x k,x.ref.field⟩ := by
  obtain ⟨hn,b,hb,ho,hc,left,right,hl,hj,hm,hd,hk⟩ := (find_iff q x k).1 h
  have hd : b.sources[k.offset]? = some k.source := by simp [hl, hj]
  have ht : ((b.sources.take k.offset).map Source.table).count k.source.table = k.ordinal := by
    rw [hl, hj, List.take_left, hk]
  simp only [Bridge.decode, expected, unpack_path, Option.bind_eq_bind, Option.bind_some, hb, hd, ht]
  simp [role, Nat.not_le.2 hn]

theorem decode_at {db : Catalog} {q : Query} {x : Site} {f : Fault} (h : At db q x f) :
    Bridge.decode q (raw q x) = some f := by
  obtain ⟨k,hk,rfl,e⟩ := at_hit h
  rw [e, decode_expected q x k hk]

theorem offset_unique (l1 r1 l2 r2 : List Source) (s u : Source)
    (h : l1 ++ s :: r1 = l2 ++ u :: r2) (ht : s.table = u.table)
    (hc : (l1.map Source.table).count s.table = (l2.map Source.table).count s.table) :
    l1.length = l2.length := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons c l2 =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl,_⟩ := h
      simp at hc
  | cons a l1 ih =>
    cases l2 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl,_⟩ := h
      simp [ht] at hc
    | cons c l2 =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      simp only [List.map_cons, List.count_cons, Nat.add_right_cancel_iff] at hc
      simp [ih l2 h hc]

theorem raw_same {db : Catalog} {q : Query} {x y : Site} {f : Fault}
    (h : At db q x f) (k : At db q y f) : raw q x = raw q y := by
  obtain ⟨a,ha,e1,r1⟩ := at_hit h
  obtain ⟨b,hb,e2,r2⟩ := at_hit k
  rw [e1] at e2
  simp only [role, Fault.mk.injEq, Role.mk.injEq] at e2
  obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := e2
  obtain ⟨_,c,hc,_,_,l1,r1',hl,hj,_,_,hk⟩ := (find_iff q x a).1 ha
  obtain ⟨_,d,hd,_,_,l2,r2',hl',hj',_,_,hk'⟩ := (find_iff q y b).1 hb
  rw [h2, hd] at hc; cases hc
  have hoff : a.offset = b.offset := by
    rw [hj, hj']
    refine offset_unique _ _ _ _ _ _ (hl.symm.trans hl') h3 ?_
    rw [← hk, h4, hk', h3]
  rw [r1, r2, expected, expected, h1, h2, h3, h5, hoff]

theorem raw_iff {db : Catalog} {q : Query} {x y : Site} {f g : Fault}
    (h : At db q x f) (k : At db q y g) : raw q x = raw q y ↔ f = g := by
  constructor
  · intro e
    have h1 := decode_at h
    rw [e, decode_at k] at h1
    exact (Option.some.inj h1).symm
  · rintro rfl; exact raw_same h k
end P0.Work
