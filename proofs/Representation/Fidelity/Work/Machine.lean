import Fidelity.Machine
import Fidelity.Work.Negative
set_option autoImplicit false
namespace Fidelity.Machine.Proof
open Suite PostSQLFix.Transport FrontierLab Recovery Negative

private lemma scan_cons (l : Limits) (judge : Judge) (s : State) (q : Query) (xs : List Query) :
    scan l judge s (q :: xs) = (tick l judge s q).bind (fun u => scan l judge u xs) := by
  unfold scan
  rw [List.foldlM_cons]
  rfl

private lemma scan_append (l : Limits) (judge : Judge) (s : State) (xs ys : List Query) :
    scan l judge s (xs ++ ys) = (scan l judge s xs).bind (fun u => scan l judge u ys) := by
  unfold scan
  exact List.foldlM_append

private lemma applyResult_bill (s : State) (q : Query) (b : Bills) (r : Option Fidelity.Path.Cursor) :
    (applyResult s q b r).bill = b := by
  cases r <;> rfl

private lemma applyResult_charges (s : State) (q : Query) (b : Bills) (r : Option Fidelity.Path.Cursor) :
    (applyResult s q b r).charges = q.src :: s.charges := by
  cases r <;> rfl

private lemma applyResult_accepted_suffix (s : State) (q : Query) (b : Bills)
    (r : Option Fidelity.Path.Cursor) : s.accepted.IsSuffix (applyResult s q b r).accepted := by
  cases r with
  | none => exact List.suffix_refl _
  | some p => exact ⟨[p.session], rfl⟩

private lemma tick_eq_some_iff (l : Limits) (judge : Judge) (s : State) (q : Query) (u : State) :
    tick l judge s q = some u ↔ ∃ b, debit l s.bill q.src = some b ∧ u = applyResult s q b (judge q) := by
  unfold tick
  cases hd : debit l s.bill q.src with
  | none =>
    simp
  | some b =>
    simp [eq_comm]

private lemma decideStep_some (E : Environment) (s : State) (q : Query) (p : Fidelity.Path.Cursor)
    (hfits : fits s q) (hstep : decideStep E q = some p) :
    accept E s.point.session q.request.proposal q.request.receipt = some p.session ∧
    s.point.visited ⊆ p.visited := by
  unfold decideStep Fidelity.Path.step at hstep
  rw [hfits] at hstep
  cases hf : Fidelity.Path.fresh s.point.visited (input q) with
  | false =>
    rw [hf] at hstep
    simp [guard] at hstep
  | true =>
    rw [hf] at hstep
    simp only [guard, ↓reduceIte, pure, bind, Option.bind_some] at hstep
    cases ha : Dominance.applyOne E s.point.session (input q).trial with
    | none =>
      rw [ha] at hstep
      cases hstep
    | some sess =>
      rw [ha] at hstep
      cases hstep
      refine ⟨ha, ?_⟩
      intro x hx
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

theorem tickExact : ∀ E cs l s q, Safe E cs → tick l (cached E cs) s q = tick l (decideStep E) s q := by
  intro E cs l s q hsafe
  unfold tick
  rw [Fidelity.Negative.Proof.noLoss E cs q hsafe]

theorem arbitrary : ∀ E cs l s xs, Safe E cs → scan l (cached E cs) s xs = scan l (decideStep E) s xs := by
  intro E cs l s xs hsafe
  have hfun : cached E cs = decideStep E := by
    funext q
    exact Fidelity.Negative.Proof.noLoss E cs q hsafe
  rw [hfun]

theorem billing : ∀ l judge s xs, (scan l judge s xs).map State.bill = Meter.pay l s.bill (ids xs) := by
  intro l judge s xs
  induction xs generalizing s with
  | nil =>
    rfl
  | cons q xs ih =>
    rw [scan_cons]
    unfold Meter.pay ids
    rw [List.map_cons, List.foldlM_cons]
    unfold tick
    cases hd : debit l s.bill q.src with
    | none =>
      rfl
    | some b =>
      simp only [bind, pure, Option.bind_some]
      have h := ih (applyResult s q b (judge q))
      rw [applyResult_bill] at h
      exact h

theorem history : ∀ l judge s xs t, scan l judge s xs = some t →
    t.charges = (ids xs).reverse ++ s.charges ∧ s.accepted.IsSuffix t.accepted := by
  intro l judge s xs t hscan
  induction xs generalizing s with
  | nil =>
    cases hscan
    exact ⟨rfl, List.suffix_refl _⟩
  | cons q xs ih =>
    rw [scan_cons] at hscan
    obtain ⟨u, htick, hrest⟩ := Option.bind_eq_some_iff.mp hscan
    obtain ⟨b, _, rfl⟩ := (tick_eq_some_iff l judge s q u).mp htick
    obtain ⟨hch, hsuf⟩ := ih (applyResult s q b (judge q)) hrest
    refine ⟨?_, (applyResult_accepted_suffix s q b (judge q)).trans hsuf⟩
    rw [hch, applyResult_charges]
    unfold ids
    simp [List.reverse_cons, List.append_assoc]

theorem replay : ∀ E l s xs t, Linked E l s xs t → scan l (decideStep E) s xs = some t := by
  intro E l s xs t hl
  induction hl with
  | nil s =>
    rfl
  | cons _ htick _ ih =>
    rw [scan_cons, htick, Option.bind_some]
    exact ih

theorem prefixRun : ∀ E l s xs ys t, Linked E l s (xs ++ ys) t ↔
    ∃ u, Linked E l s xs u ∧ Linked E l u ys t := by
  intro E l s xs ys t
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h
      exact ⟨s, Linked.nil s, h⟩
    · rintro ⟨u, hu, hys⟩
      cases hu
      exact hys
  | cons q xs ih =>
    constructor
    · intro h
      cases h with
      | cons hfits htick hrest =>
        obtain ⟨u, h1, h2⟩ := (ih _).mp hrest
        exact ⟨u, Linked.cons hfits htick h1, h2⟩
    · rintro ⟨u, h1, h2⟩
      cases h1 with
      | cons hfits htick hrest =>
        exact Linked.cons hfits htick ((ih _).mpr ⟨u, hrest, h2⟩)

theorem determinism : ∀ E l s xs t u, Linked E l s xs t → Linked E l s xs u → t = u := by
  intro E l s xs t u ht hu
  have h1 := replay E l s xs t ht
  have h2 := replay E l s xs u hu
  rw [h1] at h2
  exact Option.some.inj h2

theorem cachedReplay : ∀ E l s xs t log, Linked E l s xs t →
    scan l (cached E (build E log)) s xs = some t := by
  intro E l s xs t log hl
  rw [arbitrary E (build E log) l s xs (Fidelity.Negative.Proof.trust E log)]
  exact replay E l s xs t hl

private lemma sound_acc {E : Environment} {l : Limits} {start : Session} {s t : State}
    {xs : List Query} (hp : Recovery.Path E start s.point.session) (hl : Linked E l s xs t) :
    Recovery.Path E start t.point.session := by
  induction hl with
  | nil _ =>
    exact hp
  | @cons s u t q xs hfits htick _ ih =>
    obtain ⟨b, _, rfl⟩ := (tick_eq_some_iff l (decideStep E) s q u).mp htick
    cases hd : decideStep E q with
    | none =>
      rw [hd] at ih
      exact ih hp
    | some p =>
      rw [hd] at ih
      have hacc := (decideStep_some E s q p hfits hd).1
      exact ih (Recovery.Path.step hp hacc)

theorem sound : ∀ E l s xs t, Linked E l s xs t → Recovery.Path E s.point.session t.point.session := by
  intro E l s xs t hl
  exact sound_acc Recovery.Path.root hl

theorem ancestor : ∀ E l s xs t, Linked E l s xs t → s.point.visited ⊆ t.point.visited := by
  intro E l s xs t hl
  induction hl with
  | nil _ =>
    exact List.Subset.refl _
  | @cons s u t q xs hfits htick _ ih =>
    obtain ⟨b, _, rfl⟩ := (tick_eq_some_iff l (decideStep E) s q u).mp htick
    cases hd : decideStep E q with
    | none =>
      rw [hd] at ih
      exact ih
    | some p =>
      rw [hd] at ih
      exact (decideStep_some E s q p hfits hd).2.trans ih

theorem descent : ∀ E l s xs t, Linked E l s xs t →
    t.accepted.length + (active t.point.session.ledger).card ≤
    s.accepted.length + (active s.point.session.ledger).card := by
  intro E l s xs t hl
  induction hl with
  | nil _ =>
    exact le_rfl
  | @cons s u t q xs hfits htick _ ih =>
    obtain ⟨b, _, rfl⟩ := (tick_eq_some_iff l (decideStep E) s q u).mp htick
    cases hd : decideStep E q with
    | none =>
      rw [hd] at ih
      exact ih
    | some p =>
      rw [hd] at ih
      have hacc := (decideStep_some E s q p hfits hd).1
      have hdec := Suite.Lab.Integration.decrease E s.point.session
        q.request.proposal q.request.receipt p.session hacc
      simp only [applyResult, List.length_cons] at ih
      omega

theorem savings : ∀ E l s xs t cs, Linked E l s xs t → Safe E cs →
    t.accepted.length + (hits cs xs).length ≤ s.accepted.length + xs.length := by
  intro E l s xs t cs hl hsafe
  induction hl with
  | nil _ =>
    simp [hits]
  | @cons s u t q xs _ htick _ ih =>
    obtain ⟨b, _, rfl⟩ := (tick_eq_some_iff l (decideStep E) s q u).mp htick
    unfold hits at ih ⊢
    rw [List.filter_cons]
    cases hh : hit cs q with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      cases hd : decideStep E q with
      | none =>
        rw [hd] at ih
        simp only [applyResult] at ih
        omega
      | some p =>
        rw [hd] at ih
        simp only [applyResult, List.length_cons] at ih
        omega
    | true =>
      have hnone : decideStep E q = none := by
        rw [← Fidelity.Negative.Proof.noLoss E cs q hsafe]
        simp [cached, hh]
      rw [hnone] at ih
      simp only [↓reduceIte, List.length_cons]
      simp only [applyResult] at ih
      omega

theorem allHits : ∀ E l s xs t cs, Linked E l s xs t → Safe E cs →
    hits cs xs = xs → t.point = s.point ∧ t.accepted = s.accepted := by
  intro E l s xs t cs hl hsafe hall
  induction hl with
  | nil _ =>
    exact ⟨rfl, rfl⟩
  | @cons s u t q xs _ htick _ ih =>
    obtain ⟨b, _, rfl⟩ := (tick_eq_some_iff l (decideStep E) s q u).mp htick
    unfold hits at hall
    rw [List.filter_cons] at hall
    cases hh : hit cs q with
    | false =>
      rw [hh, if_neg Bool.false_ne_true] at hall
      have hlen := congrArg List.length hall
      have hle := List.length_filter_le (hit cs) xs
      simp only [List.length_cons] at hlen
      omega
    | true =>
      rw [hh, if_pos rfl] at hall
      have hrest : hits cs xs = xs := (List.cons.inj hall).2
      have hnone : decideStep E q = none := by
        rw [← Fidelity.Negative.Proof.noLoss E cs q hsafe]
        simp [cached, hh]
      rw [hnone] at ih
      exact ih hrest

theorem fixedBudget : ∀ E l s xs t, Linked E l s xs t → valid l s.bill →
    valid l t.bill ∧ t.bill.spent = s.bill.spent + xs.length ∧ t.bill.trials = s.bill.trials + xs.length := by
  intro E l s xs t hl hval
  induction hl with
  | nil _ =>
    exact ⟨hval, rfl, rfl⟩
  | @cons s u t q xs _ htick _ ih =>
    obtain ⟨b, hdeb, rfl⟩ := (tick_eq_some_iff l (decideStep E) s q u).mp htick
    have hbill : (applyResult s q b (decideStep E q)).bill = b := applyResult_bill s q b (decideStep E q)
    have hval' : valid l (applyResult s q b (decideStep E q)).bill := by
      rw [hbill]
      exact Recovery.cap hdeb hval
    obtain ⟨hv, hsp, htr⟩ := ih hval'
    obtain ⟨hbsp, hbtr, _⟩ := Recovery.charge hdeb
    rw [hbill, hbsp] at hsp
    rw [hbill, hbtr] at htr
    refine ⟨hv, ?_, ?_⟩ <;> simp only [List.length_cons] <;> omega

theorem counts : ∀ E l s xs t, Linked E l s xs t →
    ∀ k, t.bill.used k = s.bill.used k + (ids xs).count k := by
  intro E l s xs t hl
  induction hl with
  | nil _ =>
    intro k
    simp [ids]
  | @cons s u t q xs _ htick _ ih =>
    intro k
    obtain ⟨b, hdeb, rfl⟩ := (tick_eq_some_iff l (decideStep E) s q u).mp htick
    have hbill : (applyResult s q b (decideStep E q)).bill = b := applyResult_bill s q b (decideStep E q)
    have hused := (Recovery.charge hdeb).2.2 k
    have hih := ih k
    rw [hbill, hused] at hih
    unfold ids at hih ⊢
    rw [List.map_cons, List.count_cons]
    by_cases hk : k = q.src
    · subst hk
      rw [if_pos rfl] at hih
      rw [beq_self_eq_true, if_pos rfl]
      omega
    · have hne : (q.src == k) = false := beq_false_of_ne (Ne.symm hk)
      rw [if_neg hk] at hih
      rw [hne, if_neg Bool.false_ne_true]
      omega

theorem regression : ∀ E l s xs t, Linked E l s xs t → synced E s.point.session →
    Disjoint (active t.point.session.ledger) s.point.session.ledger.history := by
  intro E l s xs t hl hsync
  exact Recovery.noReplay (sound E l s xs t hl) hsync

theorem terminal : ∀ E l s xs t, Linked E l s xs t → active s.point.session.ledger = ∅ →
    t.point = s.point := by
  intro E l s xs t hl hclean
  induction hl with
  | nil _ =>
    rfl
  | @cons s u t q xs hfits htick _ ih =>
    obtain ⟨b, _, rfl⟩ := (tick_eq_some_iff l (decideStep E) s q u).mp htick
    have hnone : decideStep E q = none := by
      unfold decideStep Fidelity.Path.step
      rw [hfits]
      cases hf : Fidelity.Path.fresh s.point.visited (input q) with
      | false =>
        rfl
      | true =>
        simp only [guard, ↓reduceIte, pure, bind, Option.bind_some]
        have hacc : Dominance.applyOne E s.point.session (input q).trial = none :=
          Suite.Lab.Integration.cannotRunOnClean E s.point.session
            q.request.proposal q.request.receipt hclean
        rw [hacc]
        rfl
    rw [hnone] at ih
    exact ih hclean

theorem noFreeRetry : ∀ E l s xs t q cs, Linked E l s xs t → Safe E cs →
    hit cs q → t.bill.used q.src = l.perState → scan l (cached E cs) s (xs ++ [q]) = none := by
  intro E l s xs t q cs hl hsafe _hhit hfull
  rw [arbitrary E cs l s (xs ++ [q]) hsafe, scan_append, replay E l s xs t hl, Option.bind_some]
  rw [scan_cons]
  have hdeb : debit l t.bill q.src = none := by
    unfold debit
    have hnot : ¬ (t.bill.spent < l.hard ∧ t.bill.trials < l.extra ∧ t.bill.used q.src < l.perState) := by
      omega
    rw [if_neg hnot]
  have htick : tick l (decideStep E) t q = none := by
    unfold tick
    rw [hdeb]
    rfl
  rw [htick]
  rfl

theorem targets : Goals :=
  ⟨Fidelity.Machine.Proof.tickExact,
   Fidelity.Machine.Proof.arbitrary,
   Fidelity.Machine.Proof.billing,
   Fidelity.Machine.Proof.history,
   Fidelity.Machine.Proof.replay,
   Fidelity.Machine.Proof.prefixRun,
   Fidelity.Machine.Proof.determinism,
   Fidelity.Machine.Proof.cachedReplay,
   Fidelity.Machine.Proof.sound,
   Fidelity.Machine.Proof.ancestor,
   Fidelity.Machine.Proof.descent,
   Fidelity.Machine.Proof.savings,
   Fidelity.Machine.Proof.allHits,
   Fidelity.Machine.Proof.fixedBudget,
   Fidelity.Machine.Proof.counts,
   Fidelity.Machine.Proof.regression,
   Fidelity.Machine.Proof.terminal,
   Fidelity.Machine.Proof.noFreeRetry⟩

end Fidelity.Machine.Proof
