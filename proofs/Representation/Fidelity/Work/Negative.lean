import Fidelity.Negative
import Fidelity.Work.Ledger
import Fidelity.Work.Path
import FrontierLab.Work.Pruning
set_option autoImplicit false
namespace Fidelity.Negative.Proof
open Suite PostSQLFix.Transport FrontierLab Recovery

theorem exact : ∀ p q, compatibleKey p q = true ↔ p.request = q.request ∧
    Dominance.Sim (Ledger.view p.data) (Ledger.view q.data) := by
  intro p q
  unfold compatibleKey
  rw [Bool.and_eq_true, beq_iff_eq, Fidelity.Ledger.Proof.sim]

theorem lift : ∀ p q, compatibleKey p q → Cache.Covers (fact p) (fact q) := by
  intro p q h
  rcases (exact p q).mp h with ⟨hreq, hsim⟩
  exact ⟨congrArg RequestKey.proposal hreq, congrArg RequestKey.receipt hreq, hsim⟩

theorem trans : ∀ a b c, compatibleKey a b → compatibleKey b c → compatibleKey a c := by
  intro a b c hab hbc
  rcases (exact a b).mp hab with ⟨hreq1, hsim1⟩
  rcases (exact b c).mp hbc with ⟨hreq2, hsim2⟩
  exact (exact a c).mpr ⟨hreq1.trans hreq2, FrontierLab.Dominance.Proof.trans _ _ _ hsim1 hsim2⟩

theorem structural : ∀ E e, eligible E e → ∀ r,
    accept E (Ledger.view e.query.data) e.query.request.proposal r = none := by
  intro E e h r
  unfold eligible at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  cases ha : accept E (Ledger.view e.query.data) e.query.request.proposal r with
  | none => rfl
  | some t =>
    obtain ⟨u, hu, _⟩ :=
      (Suite.Lab.Integration.accept_some E (Ledger.view e.query.data) e.query.request.proposal r t).mp ha
    rw [h.2] at hu
    cases hu

theorem quarantine : ∀ E e, e.status ≠ .structural → eligible E e = false := by
  intro E e hne
  unfold eligible
  have hf : (e.status == .structural) = false := beq_false_of_ne hne
  simp [hf]

theorem source : ∀ E xs q, q ∈ build E xs → inEpoch E q ∧ ∃ e ∈ xs, e.query = q ∧ e.status = .structural := by
  intro E xs q hq
  unfold build at hq
  rcases List.mem_map.mp hq with ⟨e, he, rfl⟩
  rcases List.mem_filter.mp he with ⟨hexs, helig⟩
  unfold eligible at helig
  simp only [Bool.and_eq_true, beq_iff_eq] at helig
  exact ⟨helig.1.2, e, hexs, rfl, helig.1.1⟩

theorem trust : ∀ E xs, Safe E (build E xs) := by
  intro E xs p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  unfold build at hq
  rcases List.mem_map.mp hq with ⟨e, he, rfl⟩
  rcases List.mem_filter.mp he with ⟨_, helig⟩
  exact structural E e helig e.query.request.receipt

theorem combine : ∀ E xs ys, build E (xs ++ ys) = build E xs ++ build E ys := by
  intro E xs ys
  unfold build
  rw [List.filter_append, List.map_append]

theorem witness : ∀ cs q, hit cs q → Cache.Hit (cs.map fact) (fact q) := by
  intro cs q h
  unfold hit at h
  rcases List.any_eq_true.mp h with ⟨p, hp, hcompat⟩
  exact ⟨fact p, List.mem_map_of_mem hp, lift p q hcompat⟩

theorem rejection : ∀ E cs q, Safe E cs → hit cs q → Cache.Bad E (fact q) := by
  intro E cs q hsafe hhit
  exact FrontierLab.Cache.Proof.negative E (cs.map fact) (fact q) hsafe (witness cs q hhit)

theorem noLoss : ∀ E cs q, Safe E cs → cached E cs q = decideStep E q := by
  intro E cs q hsafe
  unfold cached
  cases hh : hit cs q with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    have hbad : Cache.Bad E (fact q) := rejection E cs q hsafe hh
    unfold decideStep Fidelity.Path.step cursor input
    cases Fidelity.Path.fresh q.ancestors ⟨q.src, q.dst, ⟨q.request.proposal, q.request.receipt⟩⟩ with
    | false => rfl
    | true =>
      have happ : Dominance.applyOne E (Ledger.view q.data) ⟨q.request.proposal, q.request.receipt⟩ = none := hbad
      dsimp only
      rw [happ]
      rfl

theorem receiptIndependent : ∀ E xs q, hit (build E xs) q → ∀ r,
    accept E (Ledger.view q.data) q.request.proposal r = none := by
  intro E xs q hhit r
  unfold hit at hhit
  rcases List.any_eq_true.mp hhit with ⟨p, hp, hcompat⟩
  rcases (exact p q).mp hcompat with ⟨hreq, hsim⟩
  unfold build at hp
  rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
  rcases List.mem_filter.mp he with ⟨_, helig⟩
  unfold eligible at helig
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at helig
  cases ha : accept E (Ledger.view q.data) q.request.proposal r with
  | none => rfl
  | some t =>
    obtain ⟨u, hspq, _⟩ :=
      (Suite.Lab.Integration.accept_some E (Ledger.view q.data) q.request.proposal r t).mp ha
    obtain ⟨v, hspp, _⟩ :=
      FrontierLab.Dominance.Proof.stagePlanMono E (Ledger.view e.query.data) (Ledger.view q.data)
        q.request.proposal u hsim hspq
    rw [← hreq, helig.2] at hspp
    cases hspp

theorem changedMode : ∀ p q, p.request.mode ≠ q.request.mode → compatibleKey p q = false := by
  intro p q hne
  cases h : compatibleKey p q with
  | false => rfl
  | true =>
    exact absurd (congrArg RequestKey.mode ((exact p q).mp h).1) hne

theorem changedText : ∀ p q, p.request.candidateText ≠ q.request.candidateText → compatibleKey p q = false := by
  intro p q hne
  cases h : compatibleKey p q with
  | false => rfl
  | true =>
    exact absurd (congrArg RequestKey.candidateText ((exact p q).mp h).1) hne

theorem expired : ∀ E xs q, inEpoch E q = false → hit (build E xs) q = false := by
  intro E xs q hne
  cases hh : hit (build E xs) q with
  | false => rfl
  | true =>
    unfold hit at hh
    rcases List.any_eq_true.mp hh with ⟨p, hp, hcompat⟩
    have hep : inEpoch E p = true := (source E xs p hp).1
    have hreq : p.request = q.request := ((exact p q).mp hcompat).1
    have heq : inEpoch E p = inEpoch E q := by
      unfold inEpoch
      rw [hreq]
    rw [heq, hne] at hep
    cases hep

theorem revalidate : ∀ E F xs, Safe F (build F xs) ∧
    (∀ q ∈ build E xs, E.snapshot ≠ F.snapshot → q ∉ build F xs) := by
  intro E F xs
  refine ⟨trust F xs, ?_⟩
  intro q hqE hne hqF
  have heE := (source E xs q hqE).1
  have heF := (source F xs q hqF).1
  unfold inEpoch at heE heF
  simp only [Bool.and_eq_true, beq_iff_eq] at heE heF
  exact hne (heE.1.symm.trans heF.1)

theorem permutation : ∀ E xs ys, xs.Perm ys → ∀ q, hit (build E xs) q = hit (build E ys) q := by
  intro E xs ys hperm q
  have hb : (build E xs).Perm (build E ys) := (hperm.filter (eligible E)).map Entry.query
  cases h1 : hit (build E xs) q <;> cases h2 : hit (build E ys) q
  · rfl
  · exfalso
    unfold hit at h1 h2
    rcases List.any_eq_true.mp h2 with ⟨p, hp, hc⟩
    have ht : (build E xs).any (fun r => compatibleKey r q) = true :=
      List.any_eq_true.mpr ⟨p, hb.mem_iff.mpr hp, hc⟩
    rw [h1] at ht
    cases ht
  · exfalso
    unfold hit at h1 h2
    rcases List.any_eq_true.mp h1 with ⟨p, hp, hc⟩
    have ht : (build E ys).any (fun r => compatibleKey r q) = true :=
      List.any_eq_true.mpr ⟨p, hb.mem_iff.mp hp, hc⟩
    rw [h2] at ht
    cases ht
  · rfl

theorem pathOnly : ∃ E q, decideStep E q = none ∧ ¬ Cache.Bad E (fact q) ∧
    (decideStep E {q with ancestors := []}).isSome := by
  let d : Ledger.Data := ⟨Diamond.q0, Diamond.q0, none, [0, 1, 2, 3], [], []⟩
  let req : RequestKey := ⟨"", "", false, 11, 7, Diamond.a.offer, Diamond.a.proofOfRun⟩
  let q : Query := ⟨d, req, [1], 0, 1⟩
  have hview : Ledger.view d = Diamond.root := by
    unfold Ledger.view Diamond.root
    have hraw : ([0, 1, 2, 3] : List Nat).toFinset = ({0, 1, 2, 3} : Finset Nat) := by decide
    have hread : Ledger.read [] = emptyMap := by
      funext _
      rfl
    have hret : ([] : List Nat).toFinset = (∅ : Finset Nat) := rfl
    rw [hraw, hread, hret]
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp Fidelity.Path.Proof.collision.1
  refine ⟨Diamond.world, q, ?_, ?_, ?_⟩
  · unfold decideStep Fidelity.Path.step cursor input
    have hf : Fidelity.Path.fresh q.ancestors ⟨q.src, q.dst, ⟨q.request.proposal, q.request.receipt⟩⟩ = false := by
      decide
    simp [hf]
  · intro hbad
    unfold Cache.Bad fact at hbad
    dsimp only [q, req] at hbad
    rw [hview] at hbad
    change Dominance.applyOne Diamond.world Diamond.root Diamond.a = none at hbad
    rw [hu] at hbad
    cases hbad
  · unfold decideStep Fidelity.Path.step cursor input
    dsimp only [q, req]
    rw [hview]
    have hf : Fidelity.Path.fresh [] ⟨0, 1, ⟨Diamond.a.offer, Diamond.a.proofOfRun⟩⟩ = true := by
      decide
    have happ : Dominance.applyOne Diamond.world Diamond.root ⟨Diamond.a.offer, Diamond.a.proofOfRun⟩ = some u := hu
    rw [hf, happ]
    rfl

theorem targets : Goals :=
  ⟨Fidelity.Negative.Proof.exact,
   Fidelity.Negative.Proof.lift,
   Fidelity.Negative.Proof.trans,
   Fidelity.Negative.Proof.structural,
   Fidelity.Negative.Proof.quarantine,
   Fidelity.Negative.Proof.source,
   Fidelity.Negative.Proof.trust,
   Fidelity.Negative.Proof.combine,
   Fidelity.Negative.Proof.witness,
   Fidelity.Negative.Proof.rejection,
   Fidelity.Negative.Proof.noLoss,
   Fidelity.Negative.Proof.receiptIndependent,
   Fidelity.Negative.Proof.changedMode,
   Fidelity.Negative.Proof.changedText,
   Fidelity.Negative.Proof.expired,
   Fidelity.Negative.Proof.revalidate,
   Fidelity.Negative.Proof.permutation,
   Fidelity.Negative.Proof.pathOnly⟩

end Fidelity.Negative.Proof
