import IdentityWork.Finite
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem same_iff (db : Catalog) (q : Query) (x : Site) (t : Query) (y : Site)
    (hx : x ∈ sites q) (hy : y ∈ sites t) :
    SameFault db q x t y ↔ ∃ f, broken db q x = some f ∧ broken db t y = some f := by
  simp only [SameFault, at_iff, hx, hy, true_and]

theorem same_role {db : Catalog} {q t : Query} {x y : Site} (h : SameFault db q x t y) :
    ∃ r, Reads q x r ∧ Reads t y r := by
  obtain ⟨f,h1,h2⟩ := h
  exact ⟨f.role,h1.2.1,h2.2.1⟩

theorem same_hits {db : Catalog} {q t : Query} {x y : Site} {h k : Hit}
    (hh : find q x = some h) (hk : find t y = some k) (e : SameFault db q x t y) :
    role x h = role y k := by
  obtain ⟨r,h1,h2⟩ := same_role e
  rw [reads_unique _ _ _ _ (find_reads q x h hh) h1, reads_unique _ _ _ _ (find_reads t y k hk) h2]

theorem reads_reader {q : Query} {x : Site} {r : Role} (h : Reads q x r) : r.reader = x.reader := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := h; rfl

theorem seek_barrier (x : Ref) (front : List Frame) (b : Block) (i : Nat) (tail : List Frame)
    (h : openOuter b = false) :
    seek x (front ++ (b,i)::tail) = seek x (front ++ [(b,i)]) := by
  induction front with
  | nil => simp only [List.nil_append]; unfold seek; simp [h]
  | cons f fs ih =>
    obtain ⟨c,j⟩ := f
    simp only [List.cons_append]
    unfold seek
    rw [ih]

theorem filter_none (extra : List Source) (n : Name) (h : ∀ s ∈ extra, s.table ≠ n) :
    (extra.map Source.table).count n = 0 := by
  rw [List.count_eq_zero]
  intro hm
  obtain ⟨s,hs,rfl⟩ := List.mem_map.1 hm
  exact h s hs rfl

theorem seek_insert (x : Ref) (b : Block) (i : Nat) (fs : List Frame) (h : Hit)
    (extra : List Source) (hs : seek x ((b,i)::fs) = some h)
    (he : ∀ s ∈ extra, ¬mentions x s ∧ s.table ≠ h.source.table) :
    ∃ k, seek x (({b with sources := extra ++ b.sources},i)::fs) = some k ∧
      k.owner = h.owner ∧ k.source = h.source ∧ k.ordinal = h.ordinal := by
  rcases (seek_cons x b i fs h).1 hs with ⟨ho,left,right,hl,hj,hm,hn,hk⟩ | ⟨hn,ho,hs⟩
  · refine ⟨⟨h.owner,(extra ++ left).length,h.source,h.ordinal⟩,
      (seek_cons _ _ _ _ _).2 (Or.inl ⟨ho,extra ++ left,right,by simp [hl],rfl,hm,?_,?_⟩),rfl,rfl,rfl⟩
    · intro d hd
      rw [List.append_assoc, List.mem_append] at hd
      exact hd.elim (fun h => (he d h).1) (hn d)
    · simp only [List.map_append, List.count_append,
        filter_none extra _ fun s hs => (he s hs).2, Nat.zero_add]
      exact hk
  · refine ⟨h,(seek_cons _ _ _ _ _).2 (Or.inr ⟨?_,ho,hs⟩),rfl,rfl,rfl⟩
    intro d hd
    rw [List.mem_append] at hd
    exact hd.elim (fun h => (he d h).1) (hn d)

theorem origins : OriginTargets where
  sitesExact := mem_sites
  separation := by
    rintro q x r ⟨b,i,left,s,right,hb,⟨hn,ho,hc⟩,hl,hm,hd,rfl⟩
    exact ⟨ho,hn⟩
  isolation := by
    rintro q x r j b ⟨_,i,left,s,right,_,⟨_,_,hc⟩,_,_,_,rfl⟩ hb h1 h2
    obtain ⟨a,b,_⟩ := hc j b h1 h2 hb
    exact ⟨b,a⟩
  resolution := referent_iff
  unique := reads_unique
  unknown := by
    intro db q x r hr hd _
    rw [Bool.eq_false_iff, Ne, supported_iff]
    intro h
    obtain ⟨cols,hc⟩ := supported_reads h hr
    rw [hd] at hc; cases hc
  ambiguous := by
    intro db q x hx hr
    rw [Bool.eq_false_iff, Ne, supported_iff]
    intro h
    obtain ⟨_,r,h⟩ := h.2.2 x ((mem_sites q x).1 hx)
    exact hr r h
  hit := by
    intro db q x f hx
    rw [at_iff]; simp [hx]
  exact := fun db q => ⟨active_nodup db q,mem_active db q⟩
  complete := fun db q h => clean_iff ((supported_iff db q).1 h)
  same := same_iff
  transitive := by
    rintro db q x t y u z ⟨f,h1,h2⟩ ⟨g,h3,h4⟩
    cases at_unique h2 h3
    exact ⟨f,h1,h4⟩
  selfJoin := by
    intro db q x t y h k hh hk _ ho e
    exact ho (congrArg Role.occurrence (same_hits hh hk e))
  reader := by
    intro db q x t y e
    obtain ⟨r,h1,h2⟩ := same_role e
    rw [← reads_reader h1, reads_reader h2]
  owner := fun db q x t y h k hh hk e => congrArg Role.owner (same_hits hh hk e)
  shadow := by
    rintro q x b i fs hc ⟨d,hd,hm⟩ r hr
    rw [← referent_iff] at hr
    simp only [referent, Option.map_eq_some_iff, find, hc] at hr
    obtain ⟨h,hs,rfl⟩ := hr
    rcases (seek_cons _ _ _ _ _).1 hs with ⟨ho,_⟩ | ⟨hn,_⟩
    · exact ho
    · exact absurd hm (hn d hd)
  barrier := by
    intro q x front b i tail hc ho
    rw [hc]; exact seek_barrier _ _ _ _ _ ho
  insertion := seek_insert
  noHiding := fun db q x f h => not_clean h
end P0.Work
