import Suite.Transactions
set_option autoImplicit false
namespace Suite.Lab.Patch

theorem last : ∀ s w, put s w w.pos = w.next := by
  intro s w
  simp [put]

theorem other : ∀ s w p, p ≠ w.pos → put s w p = s p := by
  intro s w p h
  simp [put, h]

theorem commute : ∀ s a b, a.pos ≠ b.pos → put (put s a) b = put (put s b) a := by
  intro s a b h
  funext p
  simp only [put]
  by_cases h1 : p = b.pos
  · subst h1
    simp [h.symm]
  · by_cases h2 : p = a.pos
    · subst h2
      simp [h]
    · simp [h1, h2]

theorem applyAll_apply_not_mem : ∀ s xs p, p ∉ slots xs → applyAll s xs p = s p := by
  intro s xs
  induction xs generalizing s with
  | nil =>
    intro p _
    rfl
  | cons w ws ih =>
    intro p hp
    simp only [slots, List.map_cons, List.mem_cons, not_or] at hp
    change applyAll (put s w) ws p = s p
    rw [ih (put s w) p hp.2]
    exact other s w p hp.1

theorem applyAll_apply_mem : ∀ s xs w, (slots xs).Nodup → w ∈ xs → applyAll s xs w.pos = w.next := by
  intro s xs
  induction xs generalizing s with
  | nil =>
    intro w _ hw
    cases hw
  | cons x xs ih =>
    intro w hnd hw
    simp only [slots, List.map_cons, List.nodup_cons] at hnd
    change applyAll (put s x) xs w.pos = w.next
    rcases List.mem_cons.mp hw with rfl | hmem
    · rw [applyAll_apply_not_mem (put s w) xs w.pos hnd.1]
      exact last s w
    · exact ih (put s x) w hnd.2 hmem

theorem applyAll_perm : ∀ s (xs ys : Script), (slots xs).Nodup → xs.Perm ys → applyAll s xs = applyAll s ys := by
  intro s xs ys hnd hperm
  have hnd_ys : (slots ys).Nodup := (hperm.map Write.pos).nodup_iff.mp hnd
  funext p
  by_cases hp : p ∈ slots xs
  · rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
    rw [applyAll_apply_mem s xs w hnd hw]
    rw [applyAll_apply_mem s ys w hnd_ys (hperm.mem_iff.mp hw)]
  · have hp_ys : p ∉ slots ys := mt (hperm.map Write.pos).mem_iff.mpr hp
    rw [applyAll_apply_not_mem s xs p hp]
    rw [applyAll_apply_not_mem s ys p hp_ys]

theorem patch_eq : ∀ s xs t, patch s xs = some t → t = applyAll s xs := by
  intro s xs t h
  unfold patch at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem applyAll_eq_of_represents : ∀ s t xs, Represents s t xs → applyAll s xs = t := by
  intro s t xs ⟨hnd, hmem, hnot⟩
  funext p
  by_cases hp : p ∈ slots xs
  · rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
    rw [applyAll_apply_mem s xs w hnd hw]
    exact (hmem w hw).2.1.symm
  · rw [applyAll_apply_not_mem s xs p hp]
    exact hnot p hp

private theorem valid_iff (s : Image) (xs : Script) :
    valid s xs = true ↔ (slots xs).Nodup ∧ ∀ w ∈ xs, s w.pos = w.old ∧ w.old ≠ w.next := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, bne_iff_ne]

theorem exact : ∀ s t xs, patch s xs = some t ↔ Represents s t xs := by
  intro s t xs
  constructor
  · intro h
    unfold patch at h
    split at h
    · rename_i hv
      have ht : applyAll s xs = t := Option.some.inj h
      subst ht
      rcases (valid_iff s xs).mp hv with ⟨hnd, hall⟩
      refine ⟨hnd, ?_, ?_⟩
      · intro w hw
        rcases hall w hw with ⟨h1, h2⟩
        exact ⟨h1, applyAll_apply_mem s xs w hnd hw, h2⟩
      · intro p hp
        exact (applyAll_apply_not_mem s xs p hp).symm
    · cases h
  · intro hrep
    have hv : valid s xs = true :=
      (valid_iff s xs).mpr ⟨hrep.1, fun w hw => ⟨(hrep.2.1 w hw).1, (hrep.2.1 w hw).2.2⟩⟩
    unfold patch
    rw [if_pos hv]
    exact congrArg some (applyAll_eq_of_represents s t xs hrep)

theorem changed : ∀ s t xs, patch s xs = some t → ∀ p, s p ≠ t p ↔ p ∈ slots xs := by
  intro s t xs h p
  rcases (exact s t xs).mp h with ⟨_, hmem, hnot⟩
  constructor
  · intro hne
    by_contra hp
    exact hne (hnot p hp)
  · intro hp
    rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
    rcases hmem w hw with ⟨h1, h2, h3⟩
    rw [h1, h2]
    exact h3

theorem noDrift : ∀ s t xs, patch s xs = some t → ∀ w ∈ xs, s w.pos = w.old ∧ t w.pos = w.next := by
  intro s t xs h w hw
  rcases (exact s t xs).mp h with ⟨_, hmem, _⟩
  rcases hmem w hw with ⟨h1, h2, _⟩
  exact ⟨h1, h2⟩

theorem permutation : ∀ s (xs ys : Script), xs.Perm ys → patch s xs = patch s ys := by
  intro s xs ys hperm
  have hval : valid s xs = valid s ys := by
    apply Bool.eq_iff_iff.mpr
    rw [valid_iff, valid_iff]
    constructor
    · rintro ⟨hnd, hall⟩
      exact ⟨(hperm.map Write.pos).nodup_iff.mp hnd, fun w hw => hall w (hperm.mem_iff.mpr hw)⟩
    · rintro ⟨hnd, hall⟩
      exact ⟨(hperm.map Write.pos).nodup_iff.mpr hnd, fun w hw => hall w (hperm.mem_iff.mp hw)⟩
  unfold patch
  cases hv : valid s xs
  · rw [← hval, hv]
    rfl
  · rw [← hval, hv]
    simp only [↓reduceIte]
    exact congrArg some (applyAll_perm s xs ys ((valid_iff s xs).mp hv).1 hperm)

theorem replay : ∀ s t xs, patch s xs = some t → xs ≠ [] → patch t xs = none := by
  intro s t xs h hne
  cases xs with
  | nil => exact absurd rfl hne
  | cons w ws =>
    rcases (exact s t (w :: ws)).mp h with ⟨_, hmem, _⟩
    rcases hmem w (List.mem_cons_self) with ⟨_, ht, hneq⟩
    have hv : valid t (w :: ws) = false := by
      cases hvt : valid t (w :: ws)
      · rfl
      · exfalso
        have h1 : t w.pos = w.old := ((valid_iff t (w :: ws)).mp hvt).2 w List.mem_cons_self |>.1
        exact hneq (h1.symm.trans ht)
    unfold patch
    rw [hv]
    rfl

private theorem represents_subset {s t : Image} {xs ys : Script}
    (hxs : Represents s t xs) (hys : Represents s t ys) :
    ∀ w, w ∈ xs → w ∈ ys := by
  intro w hw
  rcases hxs.2.1 w hw with ⟨h1, h2, h3⟩
  have hne : s w.pos ≠ t w.pos := by
    rw [h1, h2]
    exact h3
  have hp : w.pos ∈ slots ys := by
    by_contra hnp
    exact hne (hys.2.2 w.pos hnp)
  rcases List.mem_map.mp hp with ⟨w', hw', hpos⟩
  rcases hys.2.1 w' hw' with ⟨h1', h2', _⟩
  have heq : w' = w := by
    cases w
    cases w'
    simp only [Write.mk.injEq] at hpos ⊢
    subst hpos
    exact ⟨rfl, h1'.symm.trans h1, h2'.symm.trans h2⟩
  rwa [← heq]

theorem unique : ∀ s t xs ys, Represents s t xs → Represents s t ys → xs.Perm ys := by
  intro s t xs ys hxs hys
  have hnd_xs : xs.Nodup := hxs.1.of_map Write.pos
  have hnd_ys : ys.Nodup := hys.1.of_map Write.pos
  refine (List.perm_ext_iff_of_nodup hnd_xs hnd_ys).mpr ?_
  intro w
  exact ⟨represents_subset hxs hys w, represents_subset hys hxs w⟩

theorem delta_mem : ∀ s t ps w, w ∈ delta s t ps ↔ w.pos ∈ ps ∧ s w.pos ≠ t w.pos ∧ w = ⟨w.pos, s w.pos, t w.pos⟩ := by
  intro s t ps w
  unfold delta
  simp only [List.mem_map, List.mem_filter, List.mem_eraseDups, bne_iff_ne]
  constructor
  · rintro ⟨p, ⟨hp, hne⟩, rfl⟩
    exact ⟨hp, hne, rfl⟩
  · rintro ⟨hp, hne, heq⟩
    exact ⟨w.pos, ⟨hp, hne⟩, heq.symm⟩

private theorem slots_delta (s t : Image) (ps : List Addr) :
    slots (delta s t ps) = ps.eraseDups.filter (fun p => s p != t p) := by
  unfold slots delta
  rw [List.map_map]
  exact List.map_id _

private theorem nodup_eraseDups_aux : ∀ (n : Nat) (ps : List Addr), ps.length ≤ n → ps.eraseDups.Nodup
  | 0, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    rw [List.nodup_cons]
    constructor
    · intro hmem
      have hfilt := List.mem_eraseDups.mp hmem
      simp only [List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at hfilt
      exact hfilt.2 rfl
    · apply nodup_eraseDups_aux n
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)

theorem delta_nodup : ∀ s t ps, (slots (delta s t ps)).Nodup := by
  intro s t ps
  rw [slots_delta]
  exact (nodup_eraseDups_aux ps.length ps (Nat.le_refl _)).filter _

theorem delta_perm : ∀ s t ps qs, (∀ p, s p ≠ t p → (p ∈ ps ↔ p ∈ qs)) → (delta s t ps).Perm (delta s t qs) := by
  intro s t ps qs h
  have hnd1 : (delta s t ps).Nodup := (delta_nodup s t ps).of_map Write.pos
  have hnd2 : (delta s t qs).Nodup := (delta_nodup s t qs).of_map Write.pos
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
  intro w
  rw [delta_mem, delta_mem]
  constructor
  · rintro ⟨hp, hne, heq⟩
    exact ⟨(h w.pos hne).mp hp, hne, heq⟩
  · rintro ⟨hp, hne, heq⟩
    exact ⟨(h w.pos hne).mpr hp, hne, heq⟩

theorem deltaDomain : ∀ s t ps p, p ∈ slots (delta s t ps) ↔ p ∈ ps ∧ s p ≠ t p := by
  intro s t ps p
  rw [slots_delta]
  simp only [List.mem_filter, List.mem_eraseDups, bne_iff_ne]

theorem deltaExact : ∀ s t ps, patch s (delta s t ps) = some t ↔ ∀ p, s p ≠ t p → p ∈ ps := by
  intro s t ps
  rw [exact]
  constructor
  · rintro ⟨_, _, hnot⟩ p hne
    have hp : p ∈ slots (delta s t ps) := by
      by_contra hnp
      exact hne (hnot p hnp)
    exact ((deltaDomain s t ps p).mp hp).1
  · intro hcov
    refine ⟨delta_nodup s t ps, ?_, ?_⟩
    · intro w hw
      rcases (delta_mem s t ps w).mp hw with ⟨_, hne, heq⟩
      cases w
      simp only [Write.mk.injEq] at heq
      rcases heq with ⟨_, h1, h2⟩
      exact ⟨h1.symm, h2.symm, by rw [h1, h2]; exact hne⟩
    · intro p hp
      by_contra hne
      exact hp ((deltaDomain s t ps p).mpr ⟨hcov p hne, hne⟩)

theorem compose : ∀ a b c xs ys, patch a xs = some b → patch b ys = some c →
    patch a (squash a xs ys) = some c := by
  intro a b c xs ys h1 h2
  have hb : b = applyAll a xs := patch_eq a xs b h1
  have hc : c = applyAll b ys := patch_eq b ys c h2
  unfold squash
  rw [← hb, ← hc]
  refine (deltaExact a c (slots xs ++ slots ys)).mpr ?_
  intro p hne
  rw [List.mem_append]
  by_cases hab : a p = b p
  · right
    rw [hab] at hne
    exact (changed b c ys h2 p).mp hne
  · left
    exact (changed a b xs h1 p).mp hab

theorem cancel : ∀ a b xs ys, patch a xs = some b → patch b ys = some a → squash a xs ys = [] := by
  intro a b xs ys h1 h2
  have hb : b = applyAll a xs := patch_eq a xs b h1
  have ha : a = applyAll b ys := patch_eq b ys a h2
  unfold squash
  rw [← hb, ← ha]
  unfold delta
  simp

theorem associate : ∀ a b c d xs ys zs, patch a xs = some b → patch b ys = some c →
    patch c zs = some d → (squash a (squash a xs ys) zs).Perm (squash a xs (squash b ys zs)) := by
  intro a b c d xs ys zs h1 h2 h3
  have hxy : patch a (squash a xs ys) = some c := compose a b c xs ys h1 h2
  have hyz : patch b (squash b ys zs) = some d := compose b c d ys zs h2 h3
  have h1' : b = applyAll a xs := patch_eq a xs b h1
  have h3' : d = applyAll c zs := patch_eq c zs d h3
  have hxy' : c = applyAll a (squash a xs ys) := patch_eq a (squash a xs ys) c hxy
  have hyz' : d = applyAll b (squash b ys zs) := patch_eq b (squash b ys zs) d hyz
  change (delta a (applyAll (applyAll a (squash a xs ys)) zs) (slots (squash a xs ys) ++ slots zs)).Perm
    (delta a (applyAll (applyAll a xs) (squash b ys zs)) (slots xs ++ slots (squash b ys zs)))
  rw [← hxy', ← h3', ← h1', ← hyz']
  refine delta_perm a d _ _ ?_
  intro p hne
  have hL : p ∈ slots (squash a xs ys) ++ slots zs := by
    rw [List.mem_append]
    by_cases hac : a p = c p
    · right
      rw [hac] at hne
      exact (changed c d zs h3 p).mp hne
    · left
      exact (changed a c (squash a xs ys) hxy p).mp hac
  have hR : p ∈ slots xs ++ slots (squash b ys zs) := by
    rw [List.mem_append]
    by_cases hab : a p = b p
    · right
      rw [hab] at hne
      exact (changed b d (squash b ys zs) hyz p).mp hne
    · left
      exact (changed a b xs h1 p).mp hab
  exact iff_of_true hL hR

theorem segment : ∀ a b c xs ys, patch a xs = some b → patch b ys = some c →
    ∀ p, p ∈ slots (squash a xs ys) ↔ (p ∈ slots xs ∨ p ∈ slots ys) ∧ a p ≠ c p := by
  intro a b c xs ys h1 h2 p
  have hb : b = applyAll a xs := patch_eq a xs b h1
  have hc : c = applyAll b ys := patch_eq b ys c h2
  unfold squash
  rw [← hb, ← hc, deltaDomain, List.mem_append]

theorem targets : PatchTargets :=
  ⟨last, other, commute, exact, changed, noDrift, permutation, replay, unique,
    deltaExact, deltaDomain, compose, cancel, associate, segment⟩

end Suite.Lab.Patch
