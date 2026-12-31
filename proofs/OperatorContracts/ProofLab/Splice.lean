import Suite.Splice
import ProofLab.Search
import ProofLab.Codec
import ProofLab.Patch
import ProofLab.Integration
set_option autoImplicit false
namespace Suite.Lab.Splice

open PostSQLFix.Transport

theorem append : ∀ a xs ys, finish a (xs ++ ys) = finish (finish a xs) ys := by
  intro a xs ys
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, finish]
    exact ih x

theorem domain : ∀ a xs ys, footprint a (xs ++ ys) =
    footprint a xs ++ footprint (finish a xs) ys := by
  intro a xs ys
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, footprint, finish, List.append_assoc]
    rw [ih x]

theorem covered : ∀ a xs p, image a p ≠ image (finish a xs) p → p ∈ footprint a xs := by
  intro a xs
  induction xs generalizing a with
  | nil =>
    intro p hne
    exact absurd rfl hne
  | cons x xs ih =>
    intro p hne
    simp only [footprint, List.mem_append]
    by_cases hax : image a p = image x p
    · right
      apply ih x p
      rw [← hax]
      exact hne
    · left
      exact (Lab.Codec.exactDiff a x p).mpr hax

theorem exact : ∀ a xs, patch (image a) (net a xs) = some (image (finish a xs)) := by
  intro a xs
  unfold net
  exact (Lab.Patch.deltaExact (image a) (image (finish a xs)) (footprint a xs)).mpr (covered a xs)

theorem minimal : ∀ a xs, (net a xs).Perm (diff a (finish a xs)) := by
  intro a xs
  unfold net diff
  refine Lab.Patch.delta_perm (image a) (image (finish a xs)) (footprint a xs)
    (paths a ++ paths (finish a xs)) ?_
  intro p hne
  constructor
  · intro _
    rw [List.mem_append, Lab.Codec.addresses, Lab.Codec.addresses]
    cases ha : image a p <;> cases hf : image (finish a xs) p
    · exact absurd (ha.trans hf.symm) hne
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  · intro _
    exact covered a xs p hne

theorem invariant : ∀ a xs ys, finish a xs = finish a ys → (net a xs).Perm (net a ys) := by
  intro a xs ys h
  have h1 := minimal a xs
  have h2 := minimal a ys
  rw [h] at h1
  exact h1.trans h2.symm

theorem dedup : ∀ a xs, (slots (net a xs)).Nodup := by
  intro a xs
  exact Lab.Patch.delta_nodup (image a) (image (finish a xs)) (footprint a xs)

theorem cyclic : ∀ a xs, net a xs = [] ↔ finish a xs = a := by
  intro a xs
  constructor
  · intro h
    have hex := exact a xs
    rw [h] at hex
    have hnil : patch (image a) [] = some (image a) := by
      simp [patch, valid, slots, applyAll]
    rw [hnil] at hex
    exact Lab.Codec.extensional (Option.some.inj hex).symm
  · intro h
    unfold net
    rw [h]
    unfold delta
    have hf : (footprint a xs).eraseDups.filter (fun p => image a p != image a p) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p _
      simp
    rw [hf]
    rfl

theorem associative : ∀ a xs ys, (net a (xs ++ ys)).Perm
    (squash (image a) (net a xs) (net (finish a xs) ys)) := by
  intro a xs ys
  have hm : image (finish a xs) = applyAll (image a) (net a xs) :=
    Lab.Patch.patch_eq (image a) (net a xs) (image (finish a xs)) (exact a xs)
  have hf : image (finish (finish a xs) ys) =
      applyAll (image (finish a xs)) (net (finish a xs) ys) :=
    Lab.Patch.patch_eq (image (finish a xs)) (net (finish a xs) ys)
      (image (finish (finish a xs) ys)) (exact (finish a xs) ys)
  unfold squash
  rw [← hm, ← hf]
  change (delta (image a) (image (finish a (xs ++ ys))) (footprint a (xs ++ ys))).Perm
    (delta (image a) (image (finish (finish a xs) ys))
      (slots (net a xs) ++ slots (net (finish a xs) ys)))
  rw [append a xs ys]
  refine Lab.Patch.delta_perm (image a) (image (finish (finish a xs) ys))
    (footprint a (xs ++ ys)) (slots (net a xs) ++ slots (net (finish a xs) ys)) ?_
  intro p hne
  constructor
  · intro _
    rw [List.mem_append]
    by_cases ham : image a p = image (finish a xs) p
    · right
      have hmf : image (finish a xs) p ≠ image (finish (finish a xs) ys) p := by
        rw [← ham]
        exact hne
      exact (Lab.Patch.deltaDomain (image (finish a xs)) (image (finish (finish a xs) ys))
        (footprint (finish a xs) ys) p).mpr ⟨covered (finish a xs) ys p hmf, hmf⟩
    · left
      exact (Lab.Patch.deltaDomain (image a) (image (finish a xs))
        (footprint a xs) p).mpr ⟨covered a xs p ham, ham⟩
  · intro _
    rw [← append a xs ys] at hne
    exact covered a (xs ++ ys) p hne

theorem exactSearch : ∀ E s xs r, (merged E s xs r).isSome ↔ ∃ bs, replayable E s xs r bs := by
  intro E s xs r
  unfold merged
  rw [Lab.Search.soundComplete]
  constructor
  · rintro ⟨bs, hfrom⟩
    refine ⟨bs, hfrom, ?_⟩
    rcases hfrom with ⟨_, u, hchk, _⟩
    rcases hchk with ⟨_, a, b, ev, _, _, _, _, hSt, _⟩
    have hperm : (writesOf bs).Perm (diff s.current (finish s.current xs)) :=
      Lab.Patch.unique (image s.current) (image (finish s.current xs)) (writesOf bs)
        (diff s.current (finish s.current xs)) hSt.1.2.2.2
        (Lab.Codec.diff_represents s.current (finish s.current xs))
    exact hperm.trans (minimal s.current xs).symm
  · rintro ⟨bs, hfrom, _⟩
    exact ⟨bs, hfrom⟩

theorem sameFinal : ∀ E s xs ys r, finish s.current xs = finish s.current ys →
    merged E s xs r = merged E s ys r := by
  intro E s xs ys r h
  unfold merged
  rw [h]

theorem cannotMint : ∀ E s xs r p, p ∈ slots (net s.current xs) →
    (∀ op ∈ menuOf E s, p ∉ slots op.writes) → merged E s xs r = none := by
  intro E s xs r p hp hnone
  have hne : image s.current p ≠ image (finish s.current xs) p :=
    ((Lab.Patch.deltaDomain (image s.current) (image (finish s.current xs))
      (footprint s.current xs) p).mp hp).2
  cases hm : merged E s xs r with
  | none => rfl
  | some u =>
    exfalso
    rcases Lab.Search.noOffDraft E s (finish s.current xs) .extracted r u hm p hne with
      ⟨op, hop, w, hw, hpos, _⟩
    exact hnone op hop (List.mem_map.mpr ⟨w, hw, hpos⟩)

theorem noProgress : ∀ E s xs r, finish s.current xs = s.current → merged E s xs r = none := by
  intro E s xs r hfin
  cases hm : merged E s xs r with
  | none => rfl
  | some u =>
    exfalso
    rcases Lab.Search.noHiddenChoice E s (finish s.current xs) .extracted r u hm with
      ⟨bs, _, hacc⟩
    have hne : u.current ≠ s.current :=
      Lab.Integration.noStutter E s (proposed s (finish s.current xs) .extracted bs) r u hacc
    have hcur : u.current = finish s.current xs :=
      (Lab.Search.noReplayDrift E s (finish s.current xs) .extracted r u hm).1
    exact hne (hcur.trans hfin)

theorem noUnlockedHistory : ∀ E s xs r u, merged E s xs r = some u →
    Disjoint (active u.ledger) s.ledger.history ∧ s.ledger.history ⊆ u.ledger.history := by
  intro E s xs r u hm
  rcases Lab.Search.noHiddenChoice E s (finish s.current xs) .extracted r u hm with
    ⟨bs, _, hacc⟩
  have hret : u.ledger.history = s.ledger.history ∪ (active s.ledger \ active u.ledger) :=
    Lab.Integration.retirement E s (proposed s (finish s.current xs) .extracted bs) r u hacc
  have hsub : s.ledger.history ⊆ u.ledger.history := by
    rw [hret]
    exact Finset.subset_union_left
  have hdisj : Disjoint (active u.ledger) u.ledger.history :=
    (Lab.Integration.fresh E s (proposed s (finish s.current xs) .extracted bs) r u hacc).2
  exact ⟨Disjoint.mono_right hsub hdisj, hsub⟩

theorem oneTransition : ∀ E s xs r u, merged E s xs r = some u →
    u.current = finish s.current xs ∧
    u.ledger.history = s.ledger.history ∪ (active s.ledger \ active u.ledger) := by
  intro E s xs r u hm
  rcases Lab.Search.noHiddenChoice E s (finish s.current xs) .extracted r u hm with
    ⟨bs, _, hacc⟩
  exact ⟨(Lab.Search.noReplayDrift E s (finish s.current xs) .extracted r u hm).1,
    Lab.Integration.retirement E s (proposed s (finish s.current xs) .extracted bs) r u hacc⟩

theorem finalReceipt : ∀ E s xs r u, merged E s xs r = some u →
    active u.ledger = ∅ → ∃ a, r = some a ∧ a.sql = finish s.current xs ∧
      a.origin = s.initial ∧ usable E s.initial u.current a = true := by
  intro E s xs r u hm hact
  rcases Lab.Search.noHiddenChoice E s (finish s.current xs) .extracted r u hm with
    ⟨bs, _, hacc⟩
  rcases (Lab.Integration.accept_some E s (proposed s (finish s.current xs) .extracted bs) r u).mp
    hacc with ⟨v, _, ⟨hne, rfl⟩ | ⟨_, a, hr, hus, rfl⟩⟩
  · exact absurd hact hne
  · have hus' := hus
    unfold usable at hus'
    simp only [Bool.and_eq_true, beq_iff_eq] at hus'
    exact ⟨a, hr, hus'.1.2, hus'.1.1.2, hus⟩

theorem targets : SpliceTargets :=
  ⟨append, domain, covered, exact, minimal, invariant, dedup, cyclic, associative,
    exactSearch, sameFinal, cannotMint, noProgress, noUnlockedHistory, oneTransition,
    finalReceipt⟩

end Suite.Lab.Splice
