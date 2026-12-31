import FrontierLab.Dominance
set_option autoImplicit false
namespace FrontierLab.Dominance.Proof
open Suite PostSQLFix.Transport Recovery

theorem refl : ∀ a, Sim a a := by
  intro a
  exact ⟨rfl, rfl, rfl, rfl, rfl, Finset.Subset.refl _⟩

theorem trans : ∀ a b c, Sim a b → Sim b c → Sim a c := by
  intro a b c hab hbc
  rcases hab with ⟨hi1, hc1, ht1, hr1, hn1, hh1⟩
  rcases hbc with ⟨hi2, hc2, ht2, hr2, hn2, hh2⟩
  exact ⟨hi1.trans hi2, hc1.trans hc2, ht1.trans ht2, hr1.trans hr2, hn1.trans hn2, hh1.trans hh2⟩

theorem antisymm : ∀ a b, Sim a b → Sim b a → a = b := by
  intro a b hab hba
  cases a with
  | mk i1 c1 l1 t1 =>
    cases b with
    | mk i2 c2 l2 t2 =>
      cases l1 with
      | mk r1 n1 h1 =>
        cases l2 with
        | mk r2 n2 h2 =>
          rcases hab with ⟨hi, hc, ht, hr, hn, hh1⟩
          rcases hba with ⟨_, _, _, _, _, hh2⟩
          dsimp only at hi hc ht hr hn hh1 hh2
          subst hi hc ht hr hn
          have hh : h1 = h2 := Finset.Subset.antisymm hh1 hh2
          subst hh
          rfl

theorem activeEq : ∀ a b, Weaker a b → active a = active b := by
  intro a b h
  rcases h with ⟨hr, hn, _⟩
  unfold active
  rw [hr, hn]

theorem stageMono : ∀ a b w m ps m', Weaker a b → stage b w m ps = some m' →
    stage a w m ps = some m' := by
  intro a b w m ps m' hw h
  rcases hw with ⟨hr, hn, hh⟩
  induction ps generalizing m with
  | nil => exact h
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    rw [PostSQLFix.Transport.Proofs.stage_cons] at h ⊢
    split at h
    · cases h
    · rename_i hc
      have hxb : x ∈ b.raw ∧ y ∈ w ∧ y ∉ b.history := by
        simpa [and_assoc] using hc
      have hya : y ∉ a.history := fun hy => hxb.2.2 (hh hy)
      have hxa : ¬ ((x ∉ a.raw || y ∉ w || y ∈ a.history) = true) := by
        rw [hr]
        simp [hxb.1, hxb.2.1, hya]
      rw [if_neg hxa, hn]
      obtain ⟨m1, hm1, hrest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m2, hm2, hst⟩ := Option.bind_eq_some_iff.mp hrest
      rw [Option.bind_eq_some_iff]
      refine ⟨m1, hm1, ?_⟩
      rw [Option.bind_eq_some_iff]
      exact ⟨m2, hm2, ih m2 hst⟩

theorem prepared : ∀ a b w ps m, Weaker a b → prepare b w ps = some m →
    prepare a w ps = some m := by
  intro a b w ps m hw h
  obtain ⟨hst, hk⟩ := PostSQLFix.Transport.Proofs.prepare_spec h
  have hsta : stage a w a.names ps = some m := by
    rw [hw.2.1]
    exact stageMono a b w b.names ps m hw hst
  rw [PostSQLFix.Transport.Proofs.prepare_eq, hsta, Option.bind_some]
  have hka : ∀ x ∈ a.raw, key m x = key a.names x := by
    rw [hw.1, hw.2.1]
    exact hk
  rw [if_pos hka]

theorem commitMono : ∀ a b w ps b', Weaker a b → commit b w ps = some b' →
    ∃ a', commit a w ps = some a' ∧ Weaker a' b' := by
  intro a b w ps b' hw h
  obtain ⟨m, hp, hcard, hdis, hb'⟩ := PostSQLFix.Transport.Proofs.commit_spec h
  have hpa : prepare a w ps = some m := prepared a b w ps m hw hp
  have hact : active a = active b := activeEq a b hw
  have hcarda : (keys m w).card < (active a).card := by
    rw [hact]
    exact hcard
  have hdisa : Disjoint (keys m w) a.history :=
    Finset.disjoint_of_subset_right hw.2.2 hdis
  refine ⟨⟨w, m, a.history ∪ (active a \ keys m w)⟩, ?_, ?_⟩
  · rw [PostSQLFix.Transport.Proofs.commit_of_prepare hpa, if_pos ⟨hcarda, hdisa⟩]
  · rw [hb']
    refine ⟨rfl, rfl, ?_⟩
    rw [hact]
    exact Finset.union_subset_union hw.2.2 (Finset.Subset.refl _)

theorem exactGap : ∀ a b w ps a' b', Weaker a b →
    Disjoint (active b) b.history → commit b w ps = some b' → commit a w ps = some a' →
    b'.history \ a'.history = b.history \ a.history := by
  intro a b w ps a' b' hw hdis hb ha
  obtain ⟨mb, hpb, _, _, hb'⟩ := PostSQLFix.Transport.Proofs.commit_spec hb
  obtain ⟨ma, hpa, _, _, ha'⟩ := PostSQLFix.Transport.Proofs.commit_spec ha
  have hpb_a : prepare a w ps = some mb := prepared a b w ps mb hw hpb
  have hm : ma = mb := Option.some.inj (hpa.symm.trans hpb_a)
  subst hm
  have hact : active a = active b := activeEq a b hw
  rw [hb', ha', hact]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not]
  constructor
  · rintro ⟨hxb | ⟨hxact, hxnot⟩, hxna, hxnd⟩
    · exact ⟨hxb, hxna⟩
    · exact absurd (hxnd hxact) hxnot
  · rintro ⟨hxb, hxna⟩
    refine ⟨Or.inl hxb, hxna, ?_⟩
    intro hxact
    exact absurd hxb (Finset.disjoint_left.mp hdis hxact)

theorem stagePlanMono : ∀ E a b o t, Sim a b → stagePlan E b o = some t →
    ∃ u, stagePlan E a o = some u ∧ Weaker u t := by
  intro E a b o t hsim hsp
  rcases (Suite.Lab.Integration.exact E b o t).mp hsp with
    ⟨hsrc, aAn, bAn, ev, ha, hraw, hb, hev, hSt, hcom⟩
  obtain ⟨u, hcoma, hwu⟩ := commitMono a.ledger b.ledger (raw bAn) ev.transport t hsim.2.2.2 hcom
  refine ⟨u, (Suite.Lab.Integration.exact E a o u).mpr ?_, hwu⟩
  unfold Checked
  rw [hsim.2.1, hsim.2.2.2.1]
  exact ⟨hsrc, aAn, bAn, ev, ha, hraw, hb, hev, hSt, hcoma⟩

theorem gate : ∀ E a b o r t, Sim a b → accept E b o r = some t →
    ∃ u, accept E a o r = some u ∧ Sim u t := by
  intro E a b o r t hsim hacc
  rcases (Suite.Lab.Integration.accept_some E b o r t).mp hacc with ⟨v, hsp, hbranch⟩
  obtain ⟨u, hspa, hwu⟩ := stagePlanMono E a b o v hsim hsp
  have hact : active u = active v := activeEq u v hwu
  rcases hbranch with ⟨hne, rfl⟩ | ⟨heq, p, hr, hus, rfl⟩
  · refine ⟨⟨a.initial, o.sql, u, none⟩, ?_, hsim.1, rfl, rfl, hwu⟩
    exact (Suite.Lab.Integration.accept_some E a o r ⟨a.initial, o.sql, u, none⟩).mpr
      ⟨u, hspa, Or.inl ⟨by rw [hact]; exact hne, rfl⟩⟩
  · refine ⟨⟨a.initial, o.sql, u, some p⟩, ?_, hsim.1, rfl, rfl, hwu⟩
    exact (Suite.Lab.Integration.accept_some E a o r ⟨a.initial, o.sql, u, some p⟩).mpr
      ⟨u, hspa, Or.inr ⟨by rw [hact]; exact heq, p, hr, by rw [hsim.1]; exact hus, rfl⟩⟩

theorem contrapositive : ∀ E a b o r, Sim a b → accept E a o r = none → accept E b o r = none := by
  intro E a b o r hsim hnone
  cases h : accept E b o r with
  | none => rfl
  | some t =>
    obtain ⟨u, hu, _⟩ := gate E a b o r t hsim h
    rw [hnone] at hu
    cases hu

theorem transport : ∀ E a b xs t, Sim a b → follow E b xs = some t →
    ∃ u, follow E a xs = some u ∧ Sim u t := by
  intro E a b xs t hsim hfol
  induction xs generalizing a b with
  | nil =>
    cases hfol
    exact ⟨a, rfl, hsim⟩
  | cons x rest ih =>
    unfold follow at hfol ⊢
    rw [List.foldlM_cons] at hfol ⊢
    obtain ⟨b1, hb1, hrest⟩ := Option.bind_eq_some_iff.mp hfol
    obtain ⟨a1, ha1, hsim1⟩ := gate E a b x.offer x.proofOfRun b1 hsim hb1
    obtain ⟨u, hu, hsimu⟩ := ih a1 b1 hsim1 hrest
    refine ⟨u, ?_, hsimu⟩
    exact Option.bind_eq_some_iff.mpr ⟨a1, ha1, hu⟩

theorem outputEq : ∀ E a b, Sim a b → output E a = output E b := by
  intro E a b hsim
  have hact : active a.ledger = active b.ledger := activeEq a.ledger b.ledger hsim.2.2.2
  unfold output
  rw [hsim.1, hsim.2.1, hsim.2.2.1, hact]

theorem winner : ∀ E a b xs t, Sim a b → wins E b xs t → wins E a xs t := by
  intro E a b xs t hsim hw
  rcases hw with ⟨u, hfol, hact, hout⟩
  obtain ⟨v, hfola, hsimv⟩ := transport E a b xs u hsim hfol
  refine ⟨v, hfola, ?_, ?_⟩
  · rw [activeEq v.ledger u.ledger hsimv.2.2.2]
    exact hact
  · rw [outputEq E v u hsimv]
    exact hout

theorem legal : ∀ E a b, Sim a b → synced E b → synced E a := by
  intro E a b hsim hsync
  rcases hsync with ⟨⟨x, hx, hraw⟩, hdis⟩
  refine ⟨⟨x, ?_, ?_⟩, ?_⟩
  · rw [hsim.2.1]
    exact hx
  · rw [hsim.2.2.2.1]
    exact hraw
  · rw [activeEq a.ledger b.ledger hsim.2.2.2]
    exact Finset.disjoint_of_subset_right hsim.2.2.2.2.2 hdis

theorem cleanSource : ∀ E s x xs, active s.ledger = ∅ → follow E s (x::xs) = none := by
  intro E s x xs hclean
  unfold follow
  rw [List.foldlM_cons]
  have hnone : applyOne E s x = none :=
    Suite.Lab.Integration.cannotRunOnClean E s x.offer x.proofOfRun hclean
  rw [hnone]
  rfl

theorem bounded : ∀ E s xs t, follow E s xs = some t →
    xs.length + (active t.ledger).card ≤ (active s.ledger).card := by
  intro E s xs t hfol
  induction xs generalizing s with
  | nil =>
    cases hfol
    simp
  | cons x rest ih =>
    unfold follow at hfol
    rw [List.foldlM_cons] at hfol
    obtain ⟨s1, hs1, hrest⟩ := Option.bind_eq_some_iff.mp hfol
    have hdec := Suite.Lab.Integration.decrease E s x.offer x.proofOfRun s1 hs1
    have hih := ih s1 hrest
    simp only [List.length_cons]
    omega

theorem betterRejects : ∀ E a b xs, Sim a b → follow E a xs = none → follow E b xs = none := by
  intro E a b xs hsim hnone
  cases h : follow E b xs with
  | none => rfl
  | some t =>
    obtain ⟨u, hu, _⟩ := transport E a b xs t hsim h
    rw [hnone] at hu
    cases hu

theorem targets : Goals :=
  ⟨refl, trans, antisymm, activeEq, stageMono, prepared, commitMono, exactGap,
    stagePlanMono, gate, contrapositive, transport, outputEq, winner, legal,
    cleanSource, FrontierLab.Dominance.Proof.bounded, betterRejects⟩

end FrontierLab.Dominance.Proof
