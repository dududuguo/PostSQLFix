import Suite.Transactions
import ProofLab.Patch
set_option autoImplicit false
namespace Suite.Lab.Bundle

private theorem valid_iff (s : Image) (xs : Script) :
    valid s xs = true ↔ (slots xs).Nodup ∧ ∀ w ∈ xs, s w.pos = w.old ∧ w.old ≠ w.next := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, bne_iff_ne]

theorem supported_iff : ∀ s b, supported s b = true ↔
    b.writes ≠ [] ∧ (∀ p c, (p,c) ∈ b.reads → s p = c) ∧ valid s b.writes = true := by
  intro s b
  unfold supported
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hne, hreads⟩, hval⟩
    exact ⟨hne, fun p c hmem => hreads (p, c) hmem, hval⟩
  · rintro ⟨hne, hreads, hval⟩
    exact ⟨⟨hne, fun pc hmem => hreads pc.1 pc.2 hmem⟩, hval⟩

theorem conflict : ∀ x y, apart x y = true ↔ DisjointAccess x y := by
  intro x y
  unfold apart DisjointAccess
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.contains_iff_mem, List.mem_map]
  constructor
  · intro h p hp
    rcases h p hp with ⟨hw, hr⟩
    refine ⟨hw, fun c hc => hr ⟨(p, c), hc, rfl⟩⟩
  · intro h p hp
    rcases h p hp with ⟨hw, hr⟩
    refine ⟨hw, ?_⟩
    rintro ⟨⟨p', c⟩, hc, rfl⟩
    exact hr c hc

private theorem independent_iff (a b : Op) :
    independent a b = true ↔ DisjointAccess a b ∧ DisjointAccess b a := by
  unfold independent
  rw [Bool.and_eq_true, conflict, conflict]

theorem compatibleIff : ∀ bs, compatible bs = true ↔
    bs.Pairwise (fun a b => DisjointAccess a b ∧ DisjointAccess b a) := by
  intro bs
  induction bs with
  | nil =>
    simp [compatible]
  | cons b bs ih =>
    simp only [compatible, Bool.and_eq_true, List.all_eq_true, List.pairwise_cons,
      independent_iff, ih]

private theorem sublist_writesOf_of_mem {b : Op} {bs : Bundle} (h : b ∈ bs) :
    b.writes.Sublist (writesOf bs) := by
  induction bs with
  | nil => cases h
  | cons x xs ih =>
    rw [writesOf, List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact List.sublist_append_left b.writes (xs.flatMap Op.writes)
    · exact (ih hmem).trans (List.sublist_append_right x.writes (xs.flatMap Op.writes))

private theorem sublist_writesOf {cs bs : Bundle} (h : cs.Sublist bs) :
    (writesOf cs).Sublist (writesOf bs) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih =>
    simp only [writesOf, List.flatMap_cons] at ih ⊢
    exact ih.trans (List.sublist_append_right a.writes _)
  | cons₂ a _ ih =>
    rw [writesOf, List.flatMap_cons, writesOf, List.flatMap_cons]
    exact (List.Sublist.refl a.writes).append ih

private theorem perm_writesOf {bs cs : Bundle} (h : bs.Perm cs) :
    (writesOf bs).Perm (writesOf cs) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih =>
    rw [writesOf, List.flatMap_cons, writesOf, List.flatMap_cons]
    exact ih.append_left x.writes
  | swap x y l =>
    simp only [writesOf, List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm).append_right (l.flatMap Op.writes)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem exact : ∀ s t book bs, assemble s book bs = some t ↔ Authorized s t book bs := by
  intro s t book bs
  constructor
  · intro h
    unfold assemble at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, List.contains_iff_mem] at hcond
      rcases hcond with ⟨⟨hne, hall⟩, hcomp⟩
      refine ⟨hne, ?_, (compatibleIff bs).mp hcomp, (Lab.Patch.exact s t (writesOf bs)).mp h⟩
      intro b hb
      rcases hall b hb with ⟨hbook, hsup⟩
      rcases (supported_iff s b).mp hsup with ⟨hwne, hreads, _⟩
      exact ⟨hbook, hwne, hreads⟩
    · cases h
  · rintro ⟨hne, hall, hpw, hrep⟩
    have hcond : (!bs.isEmpty && bs.all (fun b => book.contains b && supported s b) &&
        compatible bs) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, List.contains_iff_mem]
      refine ⟨⟨hne, ?_⟩, (compatibleIff bs).mpr hpw⟩
      intro b hb
      rcases hall b hb with ⟨hbook, hwne, hreads⟩
      refine ⟨hbook, (supported_iff s b).mpr ⟨hwne, hreads, ?_⟩⟩
      rw [valid_iff]
      have hsub : b.writes.Sublist (writesOf bs) := sublist_writesOf_of_mem hb
      refine ⟨hrep.1.sublist (hsub.map Write.pos), ?_⟩
      intro w hw
      rcases hrep.2.1 w (hsub.subset hw) with ⟨h1, _, h3⟩
      exact ⟨h1, h3⟩
    unfold assemble
    rw [if_pos hcond]
    exact (Lab.Patch.exact s t (writesOf bs)).mpr hrep

theorem assemble_represents : ∀ s t book bs, assemble s book bs = some t → Represents s t (writesOf bs) := by
  intro s t book bs h
  exact ((exact s t book bs).mp h).2.2.2

theorem assemble_eq : ∀ s t book bs, assemble s book bs = some t → t = applyAll s (writesOf bs) := by
  intro s t book bs h
  exact (Lab.Patch.applyAll_eq_of_represents s t (writesOf bs) (assemble_represents s t book bs h)).symm

theorem permutation : ∀ s book (bs cs : Bundle), bs.Perm cs → assemble s book bs = assemble s book cs := by
  intro s book bs cs hperm
  have h1 : bs.isEmpty = cs.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff]
    exact ⟨fun h => by rw [h] at hperm; exact hperm.nil_eq.symm,
      fun h => by rw [h] at hperm; exact hperm.symm.nil_eq.symm⟩
  have h2 : bs.all (fun b => book.contains b && supported s b) =
      cs.all (fun b => book.contains b && supported s b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h b hb => h b (hperm.mem_iff.mpr hb), fun h b hb => h b (hperm.mem_iff.mp hb)⟩
  have h3 : compatible bs = compatible cs := by
    apply Bool.eq_iff_iff.mpr
    rw [compatibleIff, compatibleIff]
    exact hperm.pairwise_iff (fun {_ _} ⟨hxy, hyx⟩ => ⟨hyx, hxy⟩)
  have h4 : patch s (writesOf bs) = patch s (writesOf cs) :=
    Lab.Patch.permutation s (writesOf bs) (writesOf cs) (perm_writesOf hperm)
  unfold assemble
  rw [h1, h2, h3, h4]

private theorem applyAll_append (s : Image) (xs ys : Script) :
    applyAll s (xs ++ ys) = applyAll (applyAll s xs) ys := by
  unfold applyAll
  exact List.foldl_append

private theorem supported_after_disjoint {s : Image} {b c : Op}
    (hc : supported s c = true) (hdisj : DisjointAccess b c) :
    supported (applyAll s b.writes) c = true := by
  rcases (supported_iff s c).mp hc with ⟨hwne, hreads, hval⟩
  rcases (valid_iff s c.writes).mp hval with ⟨hnd, hwalls⟩
  refine (supported_iff (applyAll s b.writes) c).mpr ⟨hwne, ?_, (valid_iff _ _).mpr ⟨hnd, ?_⟩⟩
  · intro p v hpv
    have hnot : p ∉ slots b.writes := fun hp => (hdisj p hp).2 v hpv
    rw [Lab.Patch.applyAll_apply_not_mem s b.writes p hnot]
    exact hreads p v hpv
  · intro w hw
    have hwpos : w.pos ∈ slots c.writes := List.mem_map.mpr ⟨w, hw, rfl⟩
    have hnot : w.pos ∉ slots b.writes := fun hp => (hdisj w.pos hp).1 hwpos
    rw [Lab.Patch.applyAll_apply_not_mem s b.writes w.pos hnot]
    exact hwalls w hw

private theorem serial_eq_applyAll : ∀ (cs : Bundle) (s : Image),
    (∀ b ∈ cs, supported s b = true) →
    cs.Pairwise (fun a b => DisjointAccess a b ∧ DisjointAccess b a) →
    serial s cs = some (applyAll s (writesOf cs)) := by
  intro cs
  induction cs with
  | nil =>
    intro s _ _
    rfl
  | cons b rest ih =>
    intro s hsup hpw
    have hb : supported s b = true := hsup b List.mem_cons_self
    rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw_rest⟩
    unfold serial
    rw [if_pos hb]
    have hsup_rest : ∀ c ∈ rest, supported (applyAll s b.writes) c = true := by
      intro c hc
      exact supported_after_disjoint (hsup c (List.mem_cons_of_mem b hc)) (hdisj c hc).1
    rw [ih (applyAll s b.writes) hsup_rest hpw_rest]
    simp only [writesOf, List.flatMap_cons, applyAll_append]

theorem orderFree : ∀ s t book bs cs, assemble s book bs = some t → bs.Perm cs → serial s cs = some t := by
  intro s t book bs cs hasm hperm
  have hcs : assemble s book cs = some t := by
    rw [← permutation s book bs cs hperm]
    exact hasm
  have hsup : ∀ b ∈ cs, supported s b = true := by
    unfold assemble at hcs
    split at hcs
    · rename_i hcond
      simp only [Bool.and_eq_true, List.all_eq_true] at hcond
      intro b hb
      exact (hcond.1.2 b hb).2
    · cases hcs
  have hpw : cs.Pairwise (fun a b => DisjointAccess a b ∧ DisjointAccess b a) :=
    ((exact s t book cs).mp hcs).2.2.1
  rw [serial_eq_applyAll cs s hsup hpw, ← assemble_eq s t book cs hcs]

theorem monotoneAuthority : ∀ s t book more bs, assemble s book bs = some t →
    assemble s (book ++ more) bs = some t := by
  intro s t book more bs h
  rcases (exact s t book bs).mp h with ⟨hne, hall, hpw, hrep⟩
  refine (exact s t (book ++ more) bs).mpr ⟨hne, ?_, hpw, hrep⟩
  intro b hb
  rcases hall b hb with ⟨hbook, hwne, hreads⟩
  exact ⟨List.mem_append_left more hbook, hwne, hreads⟩

theorem subplan : ∀ s t book bs cs, assemble s book bs = some t →
    cs.Sublist bs → cs ≠ [] → ∃ u, assemble s book cs = some u := by
  intro s t book bs cs h hsub hne
  rcases (exact s t book bs).mp h with ⟨_, hall, hpw, hrep⟩
  have hsub_w : (writesOf cs).Sublist (writesOf bs) := sublist_writesOf hsub
  have hval : valid s (writesOf cs) = true := by
    rw [valid_iff]
    refine ⟨hrep.1.sublist (hsub_w.map Write.pos), ?_⟩
    intro w hw
    rcases hrep.2.1 w (hsub_w.subset hw) with ⟨h1, _, h3⟩
    exact ⟨h1, h3⟩
  have hpatch : patch s (writesOf cs) = some (applyAll s (writesOf cs)) := by
    unfold patch
    rw [if_pos hval]
  have hrep_cs : Represents s (applyAll s (writesOf cs)) (writesOf cs) :=
    (Lab.Patch.exact s (applyAll s (writesOf cs)) (writesOf cs)).mp hpatch
  refine ⟨applyAll s (writesOf cs), (exact s _ book cs).mpr ⟨hne, ?_, hpw.sublist hsub, hrep_cs⟩⟩
  intro b hb
  exact hall b (hsub.subset hb)

theorem unchanged : ∀ s t book bs p, assemble s book bs = some t →
    (∀ b ∈ bs, p ∉ slots b.writes) → t p = s p := by
  intro s t book bs p h hnot
  have hrep : Represents s t (writesOf bs) := assemble_represents s t book bs h
  have hp : p ∉ slots (writesOf bs) := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨w, hw, rfl⟩
    rcases List.mem_flatMap.mp hw with ⟨b, hb, hwb⟩
    exact hnot b hb (List.mem_map.mpr ⟨w, hwb, rfl⟩)
  exact (hrep.2.2 p hp).symm

theorem provenance : ∀ s t book bs p, assemble s book bs = some t → s p ≠ t p →
    ∃ b ∈ book, b ∈ bs ∧ ∃ w ∈ b.writes, w.pos = p ∧ w.old = s p ∧ w.next = t p := by
  intro s t book bs p h hne
  rcases (exact s t book bs).mp h with ⟨_, hall, _, hrep⟩
  have hp : p ∈ slots (writesOf bs) := by
    by_contra hnp
    exact hne (hrep.2.2 p hnp)
  rcases List.mem_map.mp hp with ⟨w, hw, hpos⟩
  rcases List.mem_flatMap.mp hw with ⟨b, hb, hwb⟩
  rcases hall b hb with ⟨hbook, _, _⟩
  rcases hrep.2.1 w hw with ⟨h1, h2, _⟩
  rw [hpos] at h1 h2
  exact ⟨b, hbook, hb, w, hwb, hpos, h1.symm, h2.symm⟩

theorem footprint : ∀ s t book bs, assemble s book bs = some t →
    ∀ p, s p ≠ t p ↔ ∃ b ∈ bs, p ∈ slots b.writes := by
  intro s t book bs h p
  have hpatch : patch s (writesOf bs) = some t :=
    (Lab.Patch.exact s t (writesOf bs)).mpr (assemble_represents s t book bs h)
  rw [Lab.Patch.changed s t (writesOf bs) hpatch p]
  simp only [slots, writesOf, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨w, ⟨b, hb, hwb⟩, rfl⟩
    exact ⟨b, hb, w, hwb, rfl⟩
  · rintro ⟨b, hb, w, hwb, rfl⟩
    exact ⟨w, ⟨b, hb, hwb⟩, rfl⟩

theorem nontrivial : ∀ s t book bs, assemble s book bs = some t → s ≠ t := by
  intro s t book bs h heq
  rcases (exact s t book bs).mp h with ⟨hne, hall, _, hrep⟩
  cases bs with
  | nil => exact hne rfl
  | cons b rest =>
    rcases hall b List.mem_cons_self with ⟨_, hwne, _⟩
    cases hbw : b.writes with
    | nil => exact hwne hbw
    | cons w ws =>
      have hw : w ∈ writesOf (b :: rest) := by
        refine List.mem_flatMap.mpr ⟨b, List.mem_cons_self, ?_⟩
        rw [hbw]
        exact List.mem_cons_self
      rcases hrep.2.1 w hw with ⟨h1, h2, h3⟩
      have hst : s w.pos = t w.pos := congrFun heq w.pos
      exact h3 (h1.symm.trans (hst.trans h2))

theorem enumerate : ∀ bs book, bs ∈ choices book ↔ bs.Sublist book := by
  intro bs book
  induction book generalizing bs with
  | nil =>
    simp only [choices, List.mem_singleton, List.sublist_nil]
  | cons x xs ih =>
    simp only [choices, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (hsub | ⟨cs, hsub, rfl⟩)
      · exact List.Sublist.cons x hsub
      · exact List.Sublist.cons₂ x hsub
    · intro hsub
      cases hsub with
      | cons _ h => exact Or.inl h
      | cons₂ _ h => exact Or.inr ⟨_, h, rfl⟩

theorem cardinality : ∀ book, (choices book).length = 2 ^ book.length := by
  intro book
  induction book with
  | nil => rfl
  | cons x xs ih =>
    simp only [choices, List.length_append, List.length_map, List.length_cons, ih,
      Nat.pow_succ, Nat.mul_two]

theorem exactSearch : ∀ s d book bs, bs ∈ feasible s d book ↔
    bs.Sublist book ∧ (∃ t, Authorized s t book bs) ∧
    ∀ w ∈ writesOf bs, d w.pos = w.next := by
  intro s d book bs
  unfold feasible fits
  simp only [List.mem_filter, Bool.and_eq_true, enumerate, Option.isSome_iff_exists,
    List.all_eq_true, beq_iff_eq, exact]

theorem maximum : ∀ s d book bs, bs ∈ top s d book ↔ bs ∈ feasible s d book ∧
    ∀ cs ∈ feasible s d book, (writesOf cs).length ≤ (writesOf bs).length := by
  intro s d book bs
  unfold top slots
  simp only [List.mem_filter, List.all_eq_true, decide_eq_true_eq, List.length_map]

private theorem extract_eq_some_iff (s d : Image) (book bs : Bundle) :
    extract s d book = some bs ↔ top s d book = [bs] := by
  unfold extract
  cases h : top s d book with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys => simp

theorem sound : ∀ s d book bs, extract s d book = some bs → ∃ t, Authorized s t book bs := by
  intro s d book bs h
  have hmem : bs ∈ top s d book := by
    rw [(extract_eq_some_iff s d book bs).mp h]
    exact List.mem_cons_self
  have hfeas : bs ∈ feasible s d book := ((maximum s d book bs).mp hmem).1
  exact ((exactSearch s d book bs).mp hfeas).2.1

theorem faithful : ∀ s d book bs t, extract s d book = some bs → assemble s book bs = some t →
    ∀ p, s p ≠ t p → t p = d p := by
  intro s d book bs t hext hasm p hne
  have hmem : bs ∈ top s d book := by
    rw [(extract_eq_some_iff s d book bs).mp hext]
    exact List.mem_cons_self
  have hfeas : bs ∈ feasible s d book := ((maximum s d book bs).mp hmem).1
  have hfits : ∀ w ∈ writesOf bs, d w.pos = w.next := ((exactSearch s d book bs).mp hfeas).2.2
  rcases provenance s t book bs p hasm hne with ⟨b, _, hb, w, hwb, hpos, _, hnext⟩
  have hw : w ∈ writesOf bs := List.mem_flatMap.mpr ⟨b, hb, hwb⟩
  have hdw : d w.pos = w.next := hfits w hw
  rw [hpos, hnext] at hdw
  exact hdw.symm

theorem tied : ∀ s d book x y, x ∈ top s d book → y ∈ top s d book → x ≠ y →
    extract s d book = none := by
  intro s d book x y hx hy hne
  unfold extract
  cases h : top s d book with
  | nil => rfl
  | cons z zs =>
    cases zs with
    | nil =>
      rw [h] at hx hy
      have hxz : x = z := List.mem_singleton.mp hx
      have hyz : y = z := List.mem_singleton.mp hy
      exact absurd (hxz.trans hyz.symm) hne
    | cons _ _ => rfl

theorem irrelevantDraft : ∀ s d e book, (∀ b ∈ book, ∀ p ∈ slots b.writes, d p = e p) →
    extract s d book = extract s e book := by
  intro s d e book hde
  have hfeas : feasible s d book = feasible s e book := by
    unfold feasible
    refine List.filter_congr ?_
    intro bs hbs
    have hsub : bs.Sublist book := (enumerate bs book).mp hbs
    have hfits : fits d bs = fits e bs := by
      apply Bool.eq_iff_iff.mpr
      unfold fits
      simp only [List.all_eq_true, beq_iff_eq]
      constructor
      · intro h w hw
        rcases List.mem_flatMap.mp hw with ⟨b, hb, hwb⟩
        have hpos : w.pos ∈ slots b.writes := List.mem_map.mpr ⟨w, hwb, rfl⟩
        rw [← hde b (hsub.subset hb) w.pos hpos]
        exact h w hw
      · intro h w hw
        rcases List.mem_flatMap.mp hw with ⟨b, hb, hwb⟩
        have hpos : w.pos ∈ slots b.writes := List.mem_map.mpr ⟨w, hwb, rfl⟩
        rw [hde b (hsub.subset hb) w.pos hpos]
        exact h w hw
    rw [hfits]
  unfold extract top
  rw [hfeas]

theorem noAuthorityLeak : ∀ s d book bs, extract s d book = some bs →
    ∀ b ∈ bs, b ∈ book ∧ b.writes ≠ [] := by
  intro s d book bs h b hb
  rcases sound s d book bs h with ⟨_, _, hall, _, _⟩
  rcases hall b hb with ⟨hbook, hwne, _⟩
  exact ⟨hbook, hwne⟩

theorem targets : BundleTargets :=
  ⟨conflict, compatibleIff, exact, permutation, orderFree, monotoneAuthority, subplan,
    unchanged, provenance, footprint, nontrivial, enumerate, cardinality, exactSearch,
    maximum, sound, faithful, tied, irrelevantDraft, noAuthorityLeak⟩

end Suite.Lab.Bundle
