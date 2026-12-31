import IdentityWork.MigrationProof
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem sameBlock_iff (a b : Block) : sameBlock a b = true ↔ Extension a b := by
  simp only [sameBlock, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, Extension, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨(b.sources.take (b.sources.length - a.sources.length)).map Source.table,?_,?_⟩
    · rw [← h1, ← List.map_append]
      congr 1
      simp only [List.length_take]
      rw [Nat.min_eq_left (Nat.sub_le _ _), List.take_append_drop]
    · intro n hn
      obtain ⟨d,hd,rfl⟩ := List.mem_map.1 hn
      exact h2 d hd
  · rintro ⟨front,h1,h2⟩
    have hl := congrArg List.length h1
    simp only [List.length_map, List.length_append] at hl
    have hk : b.sources.length - a.sources.length = front.length := by omega
    have hf : (b.sources.take front.length).map Source.table = front := by
      rw [List.map_take, h1, List.take_left]
    rw [hk]
    constructor
    · rw [List.length_take, Nat.min_eq_left (by omega), List.map_drop, h1, List.drop_left]
    · intro d hd
      exact h2 _ (hf ▸ List.mem_map.2 ⟨d,hd,rfl⟩)

theorem preserved_iff (a b : Block) :
    (sameBlock a b = true ∧ a.sources.length = b.sources.length) ↔ Preserved a b := by
  rw [sameBlock_iff]
  constructor
  · rintro ⟨⟨h1,h2,h3,front,h4,_⟩,hl⟩
    have := congrArg List.length h4
    simp only [List.length_map, List.length_append] at this
    have hf : front = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hf
    exact ⟨h1,h2,h3,h4.symm⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,h2,h3,[],by simp [h4],by simp⟩,by simpa using congrArg List.length h4⟩

theorem sites_length_aux (q t : Query) (i j : Nat) (hl : q.length = t.length)
    (h : ∀ x y, (x,y) ∈ q.zip t → x.refs.length = y.refs.length) :
    ((q.zipIdx i).flatMap fun (b,i) => b.refs.map fun x => (⟨i,x⟩ : Site)).length =
    ((t.zipIdx j).flatMap fun (b,i) => b.refs.map fun x => (⟨i,x⟩ : Site)).length := by
  induction q generalizing t i j with
  | nil =>
    cases t with
    | nil => rfl
    | cons => simp at hl
  | cons a q ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map]
      rw [h a b (by simp), ih t (i+1) (j+1) (by simpa using hl)
        fun x y hxy => h x y (by simp [hxy])]

theorem sites_length {q t : Query} (h : Paired Preserved q t) :
    (sites q).length = (sites t).length :=
  sites_length_aux q t 0 0 h.1 fun x y hxy => (h.2 x y hxy).2.2.1

theorem broken_isSome {db : Catalog} {q : Query} {x : Site} {r : Role} (h : Reads q x r) :
    (broken db q x).isSome = true ↔ Missing db r x.ref.field := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨h1,h2,h3⟩ := (broken_iff _ _ _ _).1 hf
    rw [reads_unique _ _ _ _ h h1, h2]; exact h3
  · intro hm; exact ⟨⟨r,x.ref.field⟩,(broken_iff _ _ _ _).2 ⟨h,rfl,hm⟩⟩

theorem sameRead_iff {db : Catalog} {q t : Query} {x y : Site} (h : ∃ r, Reads q x r) :
    sameRead db q t x y = true ↔ ∃ r, Reads q x r ∧ Reads t y r ∧
      (¬Missing db r x.ref.field → y.ref.field = x.ref.field) := by
  obtain ⟨r,hr⟩ := h
  have hr' := (referent_iff _ _ _).2 hr
  simp only [sameRead, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hr', broken_isSome hr]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨r,hr,(referent_iff _ _ _).1 h1.symm,fun hm => (h2.resolve_right hm).symm⟩
  · rintro ⟨r',h1,h2,h3⟩
    cases reads_unique _ _ _ _ hr h1
    refine ⟨((referent_iff _ _ _).2 h2).symm,?_⟩
    by_cases hm : Missing db r x.ref.field
    · exact Or.inr hm
    · exact Or.inl (h3 hm).symm

theorem frame_iff (db : Catalog) (q t : Query) (hq : Supported db q) :
    frameOK db q t = true ↔ FrameOK db q t := by
  have e1 : (q.length == t.length && (q.zip t).all (fun p =>
      sameBlock p.1 p.2 && p.1.sources.length == p.2.sources.length)) = true ↔
      Paired Preserved q t := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Paired, preserved_iff, Prod.forall]
  have e2 : ((sites q).zip (sites t)).all (fun p => sameRead db q t p.1 p.2) = true ↔
      ∀ x y, (x,y) ∈ (sites q).zip (sites t) → ∃ r, Reads q x r ∧ Reads t y r ∧
        (¬Missing db r x.ref.field → y.ref.field = x.ref.field) := by
    simp only [List.all_eq_true, Prod.forall]
    refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun h => ?_
    exact sameRead_iff (hq.2.2 x ((mem_sites q x).1 (List.of_mem_zip h).1)).2
  unfold frameOK FrameOK
  rw [Bool.and_eq_true, e1, e2]
  constructor
  · rintro ⟨h1,h2⟩; exact ⟨h1,sites_length h1,h2⟩
  · rintro ⟨h1,_,h2⟩; exact ⟨h1,h2⟩

theorem fixed_map {γ : Type} {g : Block → γ} {q t : Query} (h : Paired Preserved q t)
    (hg : ∀ a b, Preserved a b → g a = g b) : q.map g = t.map g := by
  obtain ⟨hl,h⟩ := h
  induction q generalizing t with
  | nil => cases t with
    | nil => rfl
    | cons => simp at hl
  | cons a q ih => cases t with
    | nil => simp at hl
    | cons b t =>
      simp only [List.map_cons]
      rw [hg a b (h a b (by simp)), ih (by simpa using hl) fun x y hxy => h x y (by simp [hxy])]
end P0.Work
