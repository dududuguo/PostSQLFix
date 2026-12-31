import PostSQLFix
import Proofs.Gate
import Proofs.Run
import Proofs.Safety
import Extensions.Monitor
import Extensions.Bounds
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Extensions.Bounds.Proofs
open PostSQLFix PostSQLFix.Proofs PostSQLFix.Extensions PostSQLFix.Extensions.Bounds

private theorem mem_level {n : Nat} {x : Key} :
    x ∈ level n ↔ x.1 = n ∧ x.2 < n := by
  simp only [level, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨rfl, hi⟩
  · rintro ⟨h1, h2⟩
    refine ⟨x.2, h2, ?_⟩
    cases x
    simp_all

private theorem level_zero : level 0 = ∅ := by
  simp [level]

private theorem card_level (n : Nat) : (level n).card = n := by
  have hnodup : ((List.range n).map (fun i => (n, i))).Nodup :=
    List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_range)
  simp [level, List.toFinset_card_of_nodup hnodup]

private theorem disjoint_level {a b : Nat} (h : a ≠ b) :
    Disjoint (level a) (level b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h (((mem_level.1 ha).1).symm.trans (mem_level.1 hb).1)

private theorem disjoint_level_of_lt {m : Nat} {H : Finset Key}
    (hH : ∀ x ∈ H, m < x.1) : Disjoint (level m) H := by
  rw [Finset.disjoint_left]
  intro x hx hxH
  have h1 := (mem_level.1 hx).1
  have h2 := hH x hxH
  omega

private theorem gate_step (m : Nat) (H : Finset Key)
    (hH : ∀ x ∈ H, m + 1 < x.1) :
    gate model ⟨m + 1, level (m + 1), H⟩ (.candidate m ()) =
      .accept {()} ⟨m, level m, H ∪ level (m + 1)⟩ := by
  have hlt : ¬ (level m).card ≥ (level (m + 1)).card := by
    rw [card_level, card_level]; omega
  have hdisjH : Disjoint (level m) H :=
    disjoint_level_of_lt (fun x hx => by have := hH x hx; omega)
  have hinter : (level m ∩ H).card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
    exact hdisjH
  have hsdiff : level (m + 1) \ level m = level (m + 1) :=
    Finset.sdiff_eq_self_of_disjoint (disjoint_level (by omega))
  simp [gate, model, hlt, hinter, hsdiff]

private def rejEvent : Event Nat Key Unit Unit :=
  ⟨.invalid, .reject .malformed⟩

private def accEvent (m : Nat) (H : Finset Key) : Event Nat Key Unit Unit :=
  ⟨.candidate m (), .accept {()} ⟨m, level m, H ∪ level (m + 1)⟩⟩

private theorem drive_level_aux (k m : Nat) (H : Finset Key)
    (hH : ∀ x ∈ H, m + 1 < x.1) :
    ∀ (r j rem : Nat) (es : List (Event Nat Key Unit Unit)),
      j + 1 + r = k →
      drive model k (lastTry k) (rem + r + 1) ⟨⟨m + 1, level (m + 1), H⟩, j⟩ es =
        drive model k (lastTry k) rem ⟨⟨m, level m, H ∪ level (m + 1)⟩, 0⟩
          (es ++ List.replicate r rejEvent ++ [accEvent m H])
  | 0, j, rem, es, hj => by
    have hjk : j + 1 = k := by omega
    have hlt : ¬ j ≥ k := by omega
    have hcard : (level (m + 1)).card ≠ 0 := by rw [card_level]; omega
    simp only [drive, hcard, hlt, ite_false, lastTry, hjk, ite_true,
      advance, Nat.add_sub_cancel, gate_step m H hH, recordedNext, List.replicate_zero,
      List.append_nil, accEvent]
  | r + 1, j, rem, es, hj => by
    have hne : j + 1 ≠ k := by omega
    have hlt : ¬ j ≥ k := by omega
    have hcard : (level (m + 1)).card ≠ 0 := by rw [card_level]; omega
    have hstep :
        drive model k (lastTry k) (rem + (r + 1) + 1) ⟨⟨m + 1, level (m + 1), H⟩, j⟩ es =
          drive model k (lastTry k) (rem + r + 1) ⟨⟨m + 1, level (m + 1), H⟩, j + 1⟩
            (es ++ [rejEvent]) := by
      rw [show rem + (r + 1) + 1 = (rem + r + 1) + 1 by omega]
      simp only [drive, hcard, hlt, ite_false, lastTry, hne, advance, gate, recordedNext, rejEvent]
    rw [hstep, drive_level_aux k m H hH r (j + 1) rem (es ++ [rejEvent]) (by omega)]
    simp [List.replicate_succ, List.append_assoc]

private theorem drive_level (k m rem : Nat) (H : Finset Key) (hk : 0 < k)
    (hH : ∀ x ∈ H, m + 1 < x.1) (es : List (Event Nat Key Unit Unit)) :
    drive model k (lastTry k) (rem + k) ⟨⟨m + 1, level (m + 1), H⟩, 0⟩ es =
      drive model k (lastTry k) rem ⟨⟨m, level m, H ∪ level (m + 1)⟩, 0⟩
        (es ++ List.replicate (k - 1) rejEvent ++ [accEvent m H]) := by
  have hfuel : rem + (k - 1) + 1 = rem + k := by omega
  rw [← hfuel]
  exact drive_level_aux k m H hH (k - 1) 0 rem es (by omega)

private theorem countAccept_append (xs ys : List (Event Nat Key Unit Unit)) :
    countAccept (xs ++ ys) = countAccept xs + countAccept ys := by
  simp [countAccept, List.countP_append]

private theorem countAccept_replicate_rej (r : Nat) :
    countAccept (List.replicate r rejEvent) = 0 := by
  induction r with
  | zero => simp [countAccept]
  | succ r ih =>
    rw [List.replicate_succ, countAccept_cons, ih]
    simp [rejEvent]

private theorem countAccept_singleton_acc (m : Nat) (H : Finset Key) :
    countAccept [accEvent m H] = 1 := by
  simp [countAccept, accEvent]

private theorem drive_sharp (k : Nat) (hk : 0 < k) :
    ∀ (m : Nat) (H : Finset Key) (es : List (Event Nat Key Unit Unit)),
      (∀ x ∈ H, m < x.1) →
      let z := drive model k (lastTry k) (m * k) ⟨⟨m, level m, H⟩, 0⟩ es
      z.tag = .clean ∧ z.last.state.q = 0 ∧ z.last.state.V = ∅ ∧
        countAccept z.log = countAccept es + m ∧
        z.log.length = es.length + m * k ∧
        z.last.state.H.card = H.card + triangle m
  | 0, H, es, _ => by
    simp [drive, level_zero, triangle]
  | m + 1, H, es, hH => by
    have hmul : (m + 1) * k = m * k + k := Nat.succ_mul m k
    have hH' : ∀ x ∈ H ∪ level (m + 1), m < x.1 := by
      intro x hx
      rcases Finset.mem_union.1 hx with hxH | hxL
      · have := hH x hxH; omega
      · have := (mem_level.1 hxL).1; omega
    have hdisj : Disjoint H (level (m + 1)) := (disjoint_level_of_lt hH).symm
    have hcardH : (H ∪ level (m + 1)).card = H.card + (m + 1) := by
      rw [Finset.card_union_of_disjoint hdisj, card_level]
    let es' := es ++ List.replicate (k - 1) rejEvent ++ [accEvent m H]
    have hcnt : countAccept es' = countAccept es + 1 := by
      simp [es', countAccept_append, countAccept_replicate_rej, countAccept_singleton_acc]
    have hlen : es'.length = es.length + k := by
      simp [es']
      omega
    have ih := drive_sharp k hk m (H ∪ level (m + 1)) es' hH'
    dsimp only at ih ⊢
    rw [hmul, drive_level k m (m * k) H hk hH es]
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_, ?_, ?_⟩
    · rw [ih.2.2.2.1, hcnt]; omega
    · rw [ih.2.2.2.2.1, hlen]; omega
    · rw [ih.2.2.2.2.2, hcardH, triangle]; omega

private theorem subset_seen (v : Finset Key) (es : List (Event Nat Key Unit Unit)) :
    v ⊆ seen v es := by
  induction es generalizing v with
  | nil => exact subset_rfl
  | cons e es ih =>
    simp only [seen]
    cases e.decision with
    | reject _ => exact ih v
    | accept _ s => exact Finset.subset_union_left.trans (ih (v ∪ s.V))

private theorem triangle_pred_add (n : Nat) :
    triangle (n - 1) + n = triangle n := by
  cases n with
  | zero => simp [triangle]
  | succ m => simp [triangle]

theorem sharp : Sharp := by
  intro n k hk
  obtain ⟨z, hz, hex, -, -⟩ := run_spec model k n (level n) (lastTry k) rfl
  have hz_eq : z = drive model k (lastTry k) (n * k) ⟨⟨n, level n, ∅⟩, 0⟩ [] := by
    have hrun :
        run model k n (lastTry k) =
          some (drive model k (lastTry k) (n * k) ⟨⟨n, level n, ∅⟩, 0⟩ []) := by
      simp [run, model, init, card_level, Nat.mul_comm]
    rw [hrun] at hz
    exact (Option.some.inj hz).symm
  have hmain := drive_sharp k hk n ∅ [] (by simp)
  dsimp only at hmain
  rw [← hz_eq] at hmain
  obtain ⟨htag, hq, hV, hcnt, hlen, hHcard⟩ := hmain
  simp only [countAccept, List.countP_nil, Nat.zero_add] at hcnt
  simp only [List.length_nil, Nat.zero_add] at hlen
  simp only [Finset.card_empty, Nat.zero_add] at hHcard
  have ht1 := (t1 model (passSpec model) k n (level n) z.log z.last rfl
    (execution_passTrace model hex)).1
  rw [hV, Finset.sdiff_empty] at ht1
  have hsub : level n ⊆ seen (level n) z.log := subset_seen (level n) z.log
  have hsdiff_card := Finset.card_sdiff_add_card_inter (seen (level n) z.log) (level n)
  rw [Finset.inter_eq_right.2 hsub, ← ht1, hHcard, card_level] at hsdiff_card
  have htri := triangle_pred_add n
  refine ⟨z, hz, htag, hq, hcnt, hlen, hHcard, ?_⟩
  rw [← ht1]
  omega

end PostSQLFix.Extensions.Bounds.Proofs
