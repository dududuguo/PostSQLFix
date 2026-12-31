import Suite.Lineage
set_option autoImplicit false
namespace Suite.Lab.Lineage

theorem growMono : ∀ g a b, a ⊆ b → grow g a ⊆ grow g b := by
  intro g a b hab p hp
  simp only [grow, Finset.mem_union, Finset.mem_filter] at hp ⊢
  rcases hp with h | ⟨hnode, q, hq, harc⟩
  · exact Or.inl (hab h)
  · exact Or.inr ⟨hnode, q, hab hq, harc⟩

theorem extensive : ∀ g s, s ⊆ grow g s := by
  intro g s p hp
  exact Finset.mem_union_left _ hp

theorem finite : ∀ g s n, rounds g s n ⊆ g.nodes := by
  intro g s n
  induction n with
  | zero =>
    intro p hp
    exact (Finset.mem_inter.mp hp).2
  | succ n ih =>
    intro p hp
    simp only [rounds, grow, Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with h | ⟨hnode, _⟩
    · exact ih h
    · exact hnode

theorem nested : ∀ g s i j, i ≤ j → rounds g s i ⊆ rounds g s j := by
  intro g s i j hij
  induction hij with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact Finset.Subset.trans ih (extensive g (rounds g s m))

theorem witnessed : ∀ g s n a, a ∈ rounds g s n → Flow g s a := by
  intro g s n
  induction n with
  | zero =>
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨hs, hn⟩
    exact Flow.start hs hn
  | succ n ih =>
    intro a ha
    simp only [rounds, grow, Finset.mem_union, Finset.mem_filter] at ha
    rcases ha with h | ⟨hnode, q, hq, harc⟩
    · exact ih a h
    · exact Flow.via (ih q hq) ⟨finite g s n hq, hnode, harc⟩

private lemma rounds_const_of_eq (g : Graph) (s : Finset Port) (n : Nat)
    (h : rounds g s (n + 1) = rounds g s n) : ∀ k, rounds g s (n + k) = rounds g s n := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change grow g (rounds g s (n + k)) = rounds g s n
    rw [ih]
    exact h

private lemma exists_fixed_round (g : Graph) (s : Finset Port) :
    ∃ n ≤ g.nodes.card, rounds g s (n + 1) = rounds g s n := by
  by_contra h
  push Not at h
  have hcard : ∀ k ≤ g.nodes.card + 1, k ≤ (rounds g s k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k ≤ g.nodes.card := Nat.le_of_succ_le_succ hk
      have hss : rounds g s k ⊂ rounds g s (k + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨extensive g (rounds g s k), Ne.symm (h k hk')⟩
      have hlt : (rounds g s k).card < (rounds g s (k + 1)).card := Finset.card_lt_card hss
      have hprev : k ≤ (rounds g s k).card := ih (Nat.le_succ_of_le hk')
      omega
  have hge : g.nodes.card + 1 ≤ (rounds g s (g.nodes.card + 1)).card :=
    hcard (g.nodes.card + 1) (Nat.le_refl _)
  have hle : (rounds g s (g.nodes.card + 1)).card ≤ g.nodes.card :=
    Finset.card_le_card (finite g s (g.nodes.card + 1))
  omega

private lemma rounds_eq_closure_of_le (g : Graph) (s : Finset Port) (n : Nat)
    (hn : g.nodes.card ≤ n) : rounds g s n = closure g s := by
  rcases exists_fixed_round g s with ⟨m, hm, hfix⟩
  have h1 : rounds g s n = rounds g s m := by
    have hadd : m + (n - m) = n := Nat.add_sub_of_le (Nat.le_trans hm hn)
    rw [← hadd]
    exact rounds_const_of_eq g s m hfix (n - m)
  have h2 : rounds g s g.nodes.card = rounds g s m := by
    have hadd : m + (g.nodes.card - m) = g.nodes.card := Nat.add_sub_of_le hm
    rw [← hadd]
    exact rounds_const_of_eq g s m hfix (g.nodes.card - m)
  exact h1.trans h2.symm

theorem stabilizes : ∀ g s, grow g (closure g s) = closure g s := by
  intro g s
  exact rounds_eq_closure_of_le g s (g.nodes.card + 1) (Nat.le_succ _)

theorem bound : ∀ g s n, g.nodes.card ≤ n → rounds g s n = closure g s :=
  rounds_eq_closure_of_le

theorem closed : ∀ g s, Closed g (closure g s) := by
  intro g s a b ha ⟨_, hbn, harc⟩
  rw [← stabilizes g s]
  simp only [grow, Finset.mem_union, Finset.mem_filter]
  exact Or.inr ⟨hbn, a, ha, harc⟩

theorem least : ∀ g s t, s ∩ g.nodes ⊆ t → Closed g t → closure g s ⊆ t := by
  intro g s t hbase hclosed
  suffices ∀ n, rounds g s n ⊆ t from this g.nodes.card
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    intro p hp
    simp only [rounds, grow, Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with h | ⟨hnode, q, hq, harc⟩
    · exact ih h
    · exact hclosed q p (ih hq) ⟨finite g s n hq, hnode, harc⟩

theorem exact : ∀ g s a, a ∈ closure g s ↔ Flow g s a := by
  intro g s a
  constructor
  · exact witnessed g s g.nodes.card a
  · intro hflow
    induction hflow with
    | start hs hn =>
      exact nested g s 0 g.nodes.card (Nat.zero_le _) (Finset.mem_inter.mpr ⟨hs, hn⟩)
    | via _ hedge ih =>
      exact closed g s _ _ ih hedge

theorem idem : ∀ g s, closure g (closure g s) = closure g s := by
  intro g s
  apply Finset.Subset.antisymm
  · apply least
    · exact Finset.inter_subset_left
    · exact closed g s
  · intro a ha
    have h0 : a ∈ closure g s ∩ g.nodes := Finset.mem_inter.mpr ⟨ha, finite g s g.nodes.card ha⟩
    exact nested g (closure g s) 0 g.nodes.card (Nat.zero_le _) h0

theorem monotone : ∀ g a b, a ⊆ b → closure g a ⊆ closure g b := by
  intro g a b hab
  apply least
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxa, hxn⟩
    exact nested g b 0 g.nodes.card (Nat.zero_le _) (Finset.mem_inter.mpr ⟨hab hxa, hxn⟩)
  · exact closed g b

theorem distributed : ∀ g a b, closure g (a ∪ b) = closure g a ∪ closure g b := by
  intro g a b
  apply Finset.Subset.antisymm
  · apply least
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxab, hxn⟩
      rcases Finset.mem_union.mp hxab with hxa | hxb
      · exact Finset.mem_union_left _
          (nested g a 0 g.nodes.card (Nat.zero_le _) (Finset.mem_inter.mpr ⟨hxa, hxn⟩))
      · exact Finset.mem_union_right _
          (nested g b 0 g.nodes.card (Nat.zero_le _) (Finset.mem_inter.mpr ⟨hxb, hxn⟩))
    · intro x y hx hedge
      rcases Finset.mem_union.mp hx with hxa | hxb
      · exact Finset.mem_union_left _ (closed g a x y hxa hedge)
      · exact Finset.mem_union_right _ (closed g b x y hxb hedge)
  · exact Finset.union_subset
      (monotone g a (a ∪ b) Finset.subset_union_left)
      (monotone g b (a ∪ b) Finset.subset_union_right)

theorem noSeed : ∀ g, closure g ∅ = ∅ := by
  intro g
  apply Finset.Subset.antisymm _ (Finset.empty_subset _)
  apply least
  · simp
  · intro _ _ ha _
    exact (Finset.notMem_empty _ ha).elim

theorem noContamination : ∀ g s t, Closed g t → Disjoint s t →
    (∀ a b, edge g a b → b ∈ t → a ∈ t) → Disjoint (closure g s) t := by
  intro g s t _ hdisj hback
  rw [Finset.disjoint_left]
  intro a ha hat
  have hflow := (exact g s a).mp ha
  clear ha
  induction hflow with
  | start hs _ => exact Finset.disjoint_left.mp hdisj hs hat
  | via _ hedge ih => exact ih (hback _ _ hedge hat)

theorem order : ∀ g arcs s, g.arcs.Perm arcs → closure {g with arcs := arcs} s = closure g s := by
  intro g arcs s hperm
  suffices ∀ n, rounds {g with arcs := arcs} s n = rounds g s n from this g.nodes.card
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    ext p
    simp only [rounds, ih, grow, Finset.mem_union, Finset.mem_filter, hperm.symm.mem_iff]

theorem interfaceIff : ∀ e, validExports e = true ↔ soundExports e := by
  intro e
  simp only [validExports, soundExports, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.contains_eq_mem, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, and_assoc]
  constructor
  · rintro ⟨hne, hmem, hnd, hlen, hall⟩
    exact ⟨hne, by simpa using hmem, hnd, hlen, hall⟩
  · rintro ⟨hne, hmem, hnd, hlen, hall⟩
    exact ⟨hne, by simpa using hmem, hnd, hlen, hall⟩

theorem resolves : ∀ i e n p, bindPort i e n = some p ↔
    soundExports e ∧ p.scope = i ∧ (exported e)[p.slot]? = some n := by
  intro i e n p
  constructor
  · intro h
    simp only [bindPort] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
      have hp : ⟨i, (exported e).idxOf n⟩ = p := Option.some.inj h
      subst hp
      have hlt : (exported e).idxOf n < (exported e).length :=
        List.idxOf_lt_length_of_mem hcond.2
      refine ⟨(interfaceIff e).mp hcond.1, rfl, ?_⟩
      rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
    · cases h
  · rintro ⟨hsound, hscope, hget⟩
    have hvalid : validExports e = true := (interfaceIff e).mpr hsound
    have hnodup : (exported e).Nodup := hsound.2.2.1
    have hmem : n ∈ exported e := List.mem_iff_getElem?.mpr ⟨p.slot, hget⟩
    have hcond : (validExports e && (exported e).contains n) = true := by
      simp [hvalid, hmem]
    simp only [bindPort, hcond, ↓reduceIte, Option.some.injEq]
    cases p with
    | mk scope slot =>
      simp only at hscope hget
      subst hscope
      rw [Port.mk.injEq]
      refine ⟨rfl, ?_⟩
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, heq⟩
      have hidx_lt : (exported e).idxOf n < (exported e).length :=
        List.idxOf_lt_length_of_mem hmem
      have hidx_eq : (exported e)[(exported e).idxOf n] = n :=
        List.getElem_idxOf hidx_lt
      exact (List.Nodup.getElem_inj_iff hnodup).mp (hidx_eq.trans heq.symm)

theorem noMerge : ∀ i e a b p, bindPort i e a = some p → bindPort i e b = some p → a = b := by
  intro i e a b p ha hb
  have h1 := ((resolves i e a p).mp ha).2.2
  have h2 := ((resolves i e b p).mp hb).2.2
  rw [h1] at h2
  exact Option.some.inj h2

theorem headerWins : ∀ e ns, e.header = some ns → exported e = ns := by
  intro e ns h
  simp only [exported, h, Option.getD_some]

theorem invalidArm : ∀ i e n k, k ∈ e.otherArities → k ≠ e.first.length → bindPort i e n = none := by
  intro i e n k hk hne
  simp only [bindPort]
  have hv : validExports e = false := by
    cases h : validExports e with
    | false => rfl
    | true =>
      have hs := (interfaceIff e).mp h
      exact False.elim (hne ((hs.2.2.2.2 k hk).trans hs.2.2.2.1))
  simp [hv]

theorem rename : ∀ i a b (k : Nat) x y, validExports a → validExports b →
    (exported a)[k]? = some x → (exported b)[k]? = some y → bindPort i a x = bindPort i b y := by
  intro i a b k x y ha hb hx hy
  have h1 : bindPort i a x = some ⟨i, k⟩ :=
    (resolves i a x ⟨i, k⟩).mpr ⟨(interfaceIff a).mp ha, rfl, hx⟩
  have h2 : bindPort i b y = some ⟨i, k⟩ :=
    (resolves i b y ⟨i, k⟩).mpr ⟨(interfaceIff b).mp hb, rfl, hy⟩
  rw [h1, h2]

theorem targets : LineageTargets :=
  ⟨growMono, extensive, finite, nested, witnessed, stabilizes, bound, closed, least, exact,
   idem, monotone, distributed, noSeed, noContamination, order, interfaceIff, resolves,
   noMerge, headerWins, invalidArm, rename⟩

end Suite.Lab.Lineage
