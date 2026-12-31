import IdentityWork.Resolve
import Machine
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem eraseDups_length_le {α : Type} [DecidableEq α] (l : List α) :
    l.eraseDups.length ≤ l.length := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons]
      have h := List.length_filter_le (fun b => !b == a) l
      simp only [List.length_cons] at hn ⊢
      have := ih _ (by omega) (l.filter fun b => !b == a) rfl
      omega

theorem eraseDups_eq_self {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup) :
    l.eraseDups = l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.eraseDups_cons, List.filter_eq_self.2, ih h.2]
    intro b hb
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    rintro rfl; exact h.1 hb

theorem eraseDups_length_iff {α : Type} [DecidableEq α] (l : List α) :
    l.eraseDups.length = l.length ↔ l.Nodup := by
  constructor
  · induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      rw [List.eraseDups_cons] at h
      simp only [List.length_cons] at h
      have h1 := eraseDups_length_le (l.filter fun b => !b == a)
      have h2 := List.length_filter_le (fun b => !b == a) l
      have h3 : l.filter (fun b => !b == a) = l :=
        List.filter_eq_self.2 (List.length_filter_eq_length_iff.1 (by omega))
      rw [h3] at h
      rw [List.nodup_cons]
      refine ⟨fun ha => ?_, ih (by omega)⟩
      have := List.filter_eq_self.1 h3 a ha
      simp at this
  · intro h; rw [eraseDups_eq_self l h]

theorem length_le_of_subset {α : Type} [DecidableEq α] (a b : List α) (ha : a.Nodup)
    (h : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    rw [List.nodup_cons] at ha
    have hx := h x (by simp)
    have := ih (b.erase x) ha.2 (fun y hy =>
      (List.mem_erase_of_ne (by rintro rfl; exact ha.1 hy)).2 (h y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem perm_of_mem {α : Type} [DecidableEq α] (a b : List α) (ha : a.Nodup) (hb : b.Nodup)
    (h : ∀ x, x ∈ a ↔ x ∈ b) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .refl _
    | cons y b => exact absurd ((h y).2 (by simp)) (by simp)
  | cons x a ih =>
    rw [List.nodup_cons] at ha
    have hx := (h x).1 (by simp)
    refine .trans (.cons x (ih (b.erase x) ha.2 (hb.erase x) fun y => ?_)) (List.perm_cons_erase hx).symm
    rw [hb.mem_erase_iff]
    have := h y
    simp only [List.mem_cons] at this
    constructor
    · intro hy; exact ⟨by rintro rfl; exact ha.1 hy, this.1 (Or.inr hy)⟩
    · rintro ⟨h1,h2⟩; exact (this.2 h2).resolve_left h1

theorem length_eq_of_mem {α : Type} [DecidableEq α] (a b : List α) (ha : a.Nodup) (hb : b.Nodup)
    (h : ∀ x, x ∈ a ↔ x ∈ b) : a.length = b.length := (perm_of_mem a b ha hb h).length_eq

theorem nodup_map_on {α β : Type} (g : α → β) (l : List α) (h : l.Nodup)
    (hg : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) : (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2 fun x hx y hy => hg x (by simp [hx]) y (by simp [hy])⟩
    obtain ⟨y,hy,e⟩ := List.mem_map.1 hm
    exact h.1 (hg y (by simp [hy]) a (by simp) e ▸ hy)

theorem isEmpty_false (s : String) : s.isEmpty = false ↔ s ≠ "" := by
  rw [Ne, ← String.isEmpty_iff, Bool.not_eq_true]

theorem declared_iff (db : Catalog) (b : Block) : declared db b = true ↔
    (b.sources.map Source.binder).Nodup ∧
      ∀ d ∈ b.sources, d.binder ≠ "" ∧ ∃ cols, db d.table = some cols := by
  rw [← eraseDups_length_iff, List.length_map]
  simp [declared, Option.isSome_iff_exists, isEmpty_false]

theorem supported_iff (db : Catalog) (q : Query) : supported db q = true ↔ Supported db q := by
  simp only [supported, Bool.and_eq_true, List.all_eq_true, declared_iff, Supported, mem_sites,
    Option.isSome_iff_exists, referent_iff]
  simp [isEmpty_false, and_assoc]

theorem supported_reads {db : Catalog} {q : Query} (h : Supported db q) {x : Site} {r : Role}
    (hr : Reads q x r) : ∃ cols, db r.table = some cols := by
  obtain ⟨b,i,left,s,right,hb,_,hl,_,_,rfl⟩ := hr
  exact ((h.2.1 b (List.mem_of_getElem? hb)).2 s (by simp [hl])).2

theorem active_nil (db : Catalog) (q : Query) : active db q = [] ↔ ∀ f, ¬Present db q f := by
  rw [List.eq_nil_iff_forall_not_mem]; simp only [mem_active]

theorem clean_iff {db : Catalog} {q : Query} (h : Supported db q) :
    active db q = [] ↔ Clean db q := by
  rw [active_nil]
  constructor
  · intro hn x hx
    obtain ⟨_,r,hr⟩ := h.2.2 x hx
    obtain ⟨cols,hc⟩ := supported_reads h hr
    refine ⟨r,cols,hr,hc,Classical.byContradiction fun hm => ?_⟩
    exact hn ⟨r,x.ref.field⟩ ⟨x,hx,hr,rfl,cols,hc,hm⟩
  · rintro hc f ⟨x,hx,hr,hf,cols,hd,hm⟩
    obtain ⟨r,cs,hr',hd',hm'⟩ := hc x hx
    cases reads_unique _ _ _ _ hr hr'
    rw [hd] at hd'; cases hd'
    exact hm (hf ▸ hm')

theorem not_clean {db : Catalog} {q : Query} {x : Site} {f : Fault} (h : At db q x f) :
    ¬Clean db q := by
  intro hc
  obtain ⟨hx,hr,hf,cols,hd,hm⟩ := h
  obtain ⟨r,cs,hr',hd',hm'⟩ := hc x hx
  cases reads_unique _ _ _ _ hr hr'
  rw [hd] at hd'; cases hd'
  exact hm (hf ▸ hm')

theorem fewer_iff (db : Catalog) (q t : Query) :
    Fewer db q t ↔ (active db t).length < (active db q).length := by
  constructor
  · rintro ⟨a,b,⟨na,ha⟩,⟨nb,hb⟩,hl⟩
    rw [length_eq_of_mem _ a (active_nodup db q) na fun f => by rw [ha, mem_active],
      length_eq_of_mem _ b (active_nodup db t) nb fun f => by rw [hb, mem_active]]
    exact hl
  · intro h
    exact ⟨_,_,⟨active_nodup db q,mem_active db q⟩,⟨active_nodup db t,mem_active db t⟩,h⟩
end P0.Work
