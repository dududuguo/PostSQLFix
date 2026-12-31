import IdentityWork.RawKey
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem row_iff (db : Catalog) (q : Query) (k : Raw) (f : Fault) :
    (k,f) ∈ rows db q ↔ ∃ x, At db q x f ∧ k = raw q x := by
  simp only [rows, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq, at_iff]
  constructor
  · rintro ⟨x,hx,g,hg,rfl,rfl⟩; exact ⟨x,⟨hx,hg⟩,rfl⟩
  · rintro ⟨x,⟨hx,hg⟩,rfl⟩; exact ⟨x,hx,f,hg,rfl,rfl⟩

theorem mem_rows_fst (db : Catalog) (q : Query) (k : Raw) :
    k ∈ ((rows db q).map Prod.fst).eraseDups ↔ Reported db q k := by
  rw [mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨⟨a,f⟩,h,rfl⟩
    obtain ⟨x,h,e⟩ := (row_iff _ _ _ _).1 h
    exact ⟨x,f,h,e⟩
  · rintro ⟨x,f,h,e⟩
    exact ⟨(k,f),(row_iff _ _ _ _).2 ⟨x,h,e⟩,rfl⟩

theorem required_iff (db : Catalog) (q t : Query) (p : Link) : Required db q t p ↔
    ∃ x y f, At db q x f ∧ At db t y f ∧ p = (raw q x,raw t y) := by
  constructor
  · rintro ⟨x,y,⟨f,h,k⟩,e1,e2⟩; exact ⟨x,y,f,h,k,by rw [e1,e2]⟩
  · rintro ⟨x,y,f,h,k,rfl⟩; exact ⟨x,y,⟨f,h,k⟩,rfl,rfl⟩

theorem mem_connect (a b : List (Raw × Fault)) (p : Link) :
    p ∈ connect a b ↔ ∃ k u f, (k,f) ∈ a ∧ (u,f) ∈ b ∧ p = (k,u) := by
  simp only [connect, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k,f⟩,h1,⟨u,g⟩,h2,h⟩
    split at h
    · rename_i e
      cases h
      cases eq_of_beq e
      exact ⟨k,u,f,h1,h2,rfl⟩
    · cases h
  · rintro ⟨k,u,f,h1,h2,rfl⟩
    exact ⟨_,h1,_,h2,by simp⟩

theorem mem_links (db : Catalog) (q t : Query) (p : Link) :
    p ∈ (evidence db q t).links ↔ Required db q t p := by
  simp only [evidence, mem_eraseDups, mem_connect, row_iff, required_iff]
  constructor
  · rintro ⟨k,u,f,⟨x,h,rfl⟩,⟨y,h',rfl⟩,rfl⟩; exact ⟨x,y,f,h,h',rfl⟩
  · rintro ⟨x,y,f,h,h',rfl⟩; exact ⟨_,_,f,⟨x,h,rfl⟩,⟨y,h',rfl⟩,rfl⟩

theorem faithful_evidence (db : Catalog) (q t : Query) : Faithful db q t (evidence db q t) :=
  ⟨mem_rows_fst db q,mem_rows_fst db t,mem_links db q t⟩

theorem sameSet_iff {α : Type} [DecidableEq α] (a b : List α) :
    sameSet a b = true ↔ ∀ k, k ∈ a ↔ k ∈ b := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h1,h2⟩ k; exact ⟨h1 k,h2 k⟩
  · intro h; exact ⟨fun k => (h k).1,fun k => (h k).2⟩

theorem verify_iff (db : Catalog) (q t : Query) (e : Evidence) :
    verify db q t e = true ↔ Faithful db q t e := by
  obtain ⟨h1,h2,h3⟩ := faithful_evidence db q t
  simp only [verify, Bool.and_eq_true, sameSet_iff, Faithful, h1, h2, h3, and_assoc]

theorem link_fault {db : Catalog} {q t : Query} {x y : Site} {f g : Fault}
    (hx : At db q x f) (hy : At db t y g) (h : Required db q t (raw q x,raw t y)) : f = g := by
  obtain ⟨a,b,j,h1,h2,e⟩ := (required_iff _ _ _ _).1 h
  simp only [Prod.mk.injEq] at e
  rw [(raw_iff hx h1).1 e.1, (raw_iff hy h2).1 e.2]

theorem required_left {db : Catalog} {q t : Query} {k u v : Raw}
    (h : Required db q t (k,u)) (h' : Required db q t (k,v)) : u = v := by
  obtain ⟨a,b,j,h1,h2,e⟩ := (required_iff _ _ _ _).1 h
  obtain ⟨a',b',j',h1',h2',e'⟩ := (required_iff _ _ _ _).1 h'
  simp only [Prod.mk.injEq] at e e'
  cases (raw_iff h1 h1').1 (e.1.symm.trans e'.1)
  rw [e.2, e'.2]; exact raw_same h2 h2'

theorem required_symm {db : Catalog} {q t : Query} {k u : Raw} :
    Required db q t (k,u) ↔ Required db t q (u,k) := by
  simp only [required_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨x,y,f,h1,h2,e1,e2⟩; exact ⟨y,x,f,h2,h1,e2,e1⟩
  · rintro ⟨x,y,f,h1,h2,e1,e2⟩; exact ⟨y,x,f,h2,h1,e2,e1⟩

theorem raw_count (db : Catalog) (q t : Query) :
    (evidence db q t).previous.length = (active db q).length := by
  have hn : (evidence db q t).previous.Nodup := nodup_eraseDups _
  have hm := (faithful_evidence db q t).1
  rw [← List.length_map (as := (evidence db q t).previous) (Bridge.decode q),
    ← List.length_map (as := active db q) some]
  apply length_eq_of_mem
  · refine nodup_map_on _ _ hn ?_
    intro a ha b hb e
    obtain ⟨x,f,h,rfl⟩ := (hm a).1 ha
    obtain ⟨y,g,k,rfl⟩ := (hm b).1 hb
    rw [decode_at h, decode_at k] at e
    exact (raw_iff h k).2 (Option.some.inj e)
  · exact nodup_map_on _ _ (active_nodup db q) fun _ _ _ _ e => Option.some.inj e
  · intro z
    simp only [List.mem_map, hm, mem_active]
    constructor
    · rintro ⟨_,⟨x,f,h,rfl⟩,rfl⟩; exact ⟨f,⟨x,h⟩,(decode_at h).symm⟩
    · rintro ⟨f,⟨x,h⟩,rfl⟩; exact ⟨_,⟨x,f,h,rfl⟩,decode_at h⟩

theorem exact_delta (db : Catalog) (q t : Query) : (evidence db q t).links.length =
    ((active db q).filter fun f => (active db t).contains f).length := by
  have hn : (evidence db q t).links.Nodup := nodup_eraseDups _
  rw [← List.length_map (as := (evidence db q t).links) (fun p => Bridge.decode q p.1),
    ← List.length_map (as := (active db q).filter _) some]
  apply length_eq_of_mem
  · refine nodup_map_on _ _ hn ?_
    rintro ⟨a,u⟩ ha ⟨b,v⟩ hb e
    have ha := (mem_links _ _ _ _).1 ha
    have hb := (mem_links _ _ _ _).1 hb
    obtain ⟨x,_,f,h,_,e1⟩ := (required_iff _ _ _ _).1 ha
    obtain ⟨y,_,g,k,_,e2⟩ := (required_iff _ _ _ _).1 hb
    simp only [Prod.mk.injEq] at e1 e2
    have hab : a = b := by
      simp only [e1.1, e2.1, decode_at h, decode_at k] at e
      rw [e1.1, e2.1]; exact (raw_iff h k).2 (Option.some.inj e)
    subst hab
    rw [required_left ha hb]
  · exact nodup_map_on _ _ ((active_nodup db q).filter _) fun _ _ _ _ e => Option.some.inj e
  · intro z
    simp only [List.mem_map, mem_links, required_iff, List.mem_filter, List.contains_iff_mem,
      mem_active]
    constructor
    · rintro ⟨_,⟨x,y,f,h,k,rfl⟩,rfl⟩; exact ⟨f,⟨⟨x,h⟩,⟨y,k⟩⟩,(decode_at h).symm⟩
    · rintro ⟨f,⟨⟨x,h⟩,⟨y,k⟩⟩,rfl⟩; exact ⟨_,⟨x,y,f,h,k,rfl⟩,decode_at h⟩

theorem migration : MigrationTargets where
  wireExact := fun _ q x h _ _ e => raw_expected q x h e
  rawReflects := fun _ _ _ _ _ _ _ h k => raw_iff h k
  rowMeaning := row_iff
  synth := faithful_evidence
  checkIff := verify_iff
  pairIff := by
    intro db q t e x y f g _ _ hv hx hy
    rw [((verify_iff _ _ _ _).1 hv).2.2]
    constructor
    · exact link_fault hx hy
    · rintro rfl; exact ⟨x,y,⟨f,hx,hy⟩,rfl,rfl⟩
  noOmission := by
    intro db q t e x y hs hn
    rw [Bool.eq_false_iff, Ne, verify_iff]
    intro h; exact hn ((h.2.2 _).2 ⟨x,y,hs,rfl,rfl⟩)
  noForeign := by
    intro db q t e p hp hn
    rw [Bool.eq_false_iff, Ne, verify_iff]
    intro h; exact hn ((h.2.2 _).1 hp)
  noCollapse := by
    intro db q t e k u v _ _ hv h1 h2
    have h := ((verify_iff _ _ _ _).1 hv).2.2
    exact required_left ((h _).1 h1) ((h _).1 h2)
  noFusion := by
    intro db q t e k u v _ _ hv h1 h2
    have h := ((verify_iff _ _ _ _).1 hv).2.2
    exact required_left (required_symm.1 ((h _).1 h1)) (required_symm.1 ((h _).1 h2))
  transpose := fun db q t k h => by rw [mem_links, mem_links]; exact required_symm
  compose := by
    intro db q t u k h j _ h1 h2
    rw [mem_links] at h1 h2 ⊢
    obtain ⟨x,y,f,a,b,e⟩ := (required_iff _ _ _ _).1 h1
    obtain ⟨y',z,g,c,d,e'⟩ := (required_iff _ _ _ _).1 h2
    simp only [Prod.mk.injEq] at e e'
    cases (raw_iff b c).1 (e.2.symm.trans e'.1)
    exact (required_iff _ _ _ _).2 ⟨x,z,f,a,d,by rw [e.1,e'.2]⟩
  rawCount := fun db q t _ => raw_count db q t
  exactDelta := fun db q t _ _ => exact_delta db q t
  inputOrder := by
    intro db q t e hv a b c ha hb hc
    rw [verify_iff] at hv ⊢
    exact ⟨fun k => ha.mem_iff.trans (hv.1 k),fun k => hb.mem_iff.trans (hv.2.1 k),
      fun k => hc.mem_iff.trans (hv.2.2 k)⟩
end P0.Work
