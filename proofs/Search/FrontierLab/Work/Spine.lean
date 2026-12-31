import FrontierLab.Spine
import FrontierLab.Work.Replay
set_option autoImplicit false
namespace FrontierLab.Spine.Proof
open Suite PostSQLFix.Transport Recovery Replay

theorem line_cons {E : Environment} {s t : Session} {ps : List Session} :
    Line E s (t::ps) → (ps = [] ∧ t = s) ∨
      ∃ u qs a r, ps = u::qs ∧ Line E s (u::qs) ∧ accept E u a r = some t ∧ active t.ledger ≠ ∅ := by
  intro h
  cases h with
  | rootOnly => exact Or.inl ⟨rfl, rfl⟩
  | push hline hacc hact => exact Or.inr ⟨_, _, _, _, rfl, hline, hacc, hact⟩

theorem line : ∀ E k n c es d s, Line E s (stack c) → replay E k n c es = some d →
    Line E s (stack d) := by
  intro E k n c es
  induction es generalizing c with
  | nil =>
    intro d s hline hrep
    change some c = some d at hrep
    cases hrep
    exact hline
  | cons e es ih =>
    intro d s hline hrep
    change (step E k n c e).bind (fun u => replay E k n u es) = some d at hrep
    rw [Option.bind_eq_some_iff] at hrep
    rcases hrep with ⟨u, hstep, hrest⟩
    apply ih u d s _ hrest
    cases hg : e.grant with
    | none =>
      rcases FrontierLab.Replay.Proof.refuse E k n c e u hstep hg with ⟨htip, hpar, _⟩
      unfold stack at hline ⊢
      rw [htip, hpar]
      exact hline
    | some a =>
      rcases FrontierLab.Replay.Proof.commitStep E k n c e u a hstep hg with ⟨hacc, hpar, _, hact, _⟩
      unfold stack at hline ⊢
      rw [hpar]
      exact Line.push hline hacc hact

theorem bottom : ∀ E s xs, Line E s xs → xs.getLast? = some s := by
  intro E s xs h
  induction h with
  | rootOnly => rfl
  | push _ _ _ ih => exact ih

theorem suffix : ∀ E s pre t post, Line E s (pre ++ t::post) → Line E s (t::post) := by
  intro E s pre
  induction pre with
  | nil =>
    intro t post h
    exact h
  | cons _ xs ih =>
    intro t post h
    rw [List.cons_append] at h
    rcases line_cons h with ⟨hnil, _⟩ | ⟨_, _, _, _, hps, hline, _, _⟩
    · simp at hnil
    · rw [← hps] at hline
      exact ih t post hline

theorem strict : ∀ E s xs, Line E s xs → xs.Pairwise (fun a b => height a < height b) := by
  intro E s xs h
  induction h with
  | rootOnly => exact List.pairwise_singleton _ _
  | @push t u _ a r _ hacc _ ih =>
    have hlt : height t < height u := Suite.Solution.all.integration.decrease E u a r t hacc
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hlt
    · exact Nat.lt_trans hlt ((List.pairwise_cons.mp ih).1 x hx')

theorem bounded : ∀ E s t ps, Line E s (t::ps) → height t + ps.length ≤ height s := by
  intro E s t ps h
  generalize hxs : t :: ps = xs at h
  induction h generalizing t ps with
  | rootOnly =>
    cases hxs
    simp
  | @push t' u qs a r _ hacc _ ih =>
    cases hxs
    have h1 := ih u qs rfl
    have hlt : height t' < height u := Suite.Solution.all.integration.decrease E u a r t' hacc
    simp only [List.length_cons]
    omega

theorem fromRoot : ∀ E s xs, Line E s xs → ∀ t ∈ xs, Path E s t := by
  intro E s xs h
  induction h with
  | rootOnly =>
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    exact Path.root
  | @push _ u _ _ _ _ hacc _ ih =>
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Path.step (ih u (List.mem_cons_self ..)) hacc
    · exact ih x hx'

theorem line_path {E : Environment} {s : Session} {xs : List Session} :
    Line E s xs → ∀ t ∈ xs, Path E s t :=
  fromRoot E s xs

private theorem line_mid_path {E : Environment} {s u t : Session}
    {mid post : List Session} (h : Line E s (u :: (mid ++ t :: post))) : Path E t u := by
  induction mid generalizing u with
  | nil =>
    rw [List.nil_append] at h
    rcases line_cons h with ⟨hnil, _⟩ | ⟨_, _, _, _, hps, _, hacc, _⟩
    · cases hnil
    · cases hps
      exact Path.step Path.root hacc
  | cons _ _ ih =>
    rw [List.cons_append] at h
    rcases line_cons h with ⟨hnil, _⟩ | ⟨_, _, _, _, hps, hline, hacc, _⟩
    · cases hnil
    · cases hps
      exact Path.step (ih hline) hacc

theorem between : ∀ E s xs, Line E s xs → ∀ t u, older xs t u → Path E t u := by
  intro E s xs h t u ⟨pre, mid, post, hxs⟩
  subst hxs
  exact line_mid_path (FrontierLab.Spine.Proof.suffix E s pre u (mid ++ t :: post) h)

theorem allSynced : ∀ E s xs, Line E s xs → synced E s → ∀ t ∈ xs, synced E t := by
  intro E s xs h hsync t ht
  exact Recovery.sync (FrontierLab.Spine.Proof.fromRoot E s xs h t ht) hsync

private theorem older_mem_left {xs : List Session} {t u : Session} (h : older xs t u) : t ∈ xs := by
  rcases h with ⟨pre, mid, post, rfl⟩
  simp

theorem everyAncestor : ∀ E s xs, Line E s xs → synced E s →
    ∀ t u, older xs t u → follows u t := by
  intro E s xs h hsync t u hold
  have hp : Path E t u := FrontierLab.Spine.Proof.between E s xs h t u hold
  have htsync : synced E t :=
    FrontierLab.Spine.Proof.allSynced E s xs h hsync t (older_mem_left hold)
  exact ⟨Recovery.origin hp, Recovery.history hp, Recovery.locks hp, Recovery.noReplay hp htsync⟩

private theorem split_mem {α : Type*} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ pre post, xs = pre ++ x :: post := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨[], ys, rfl⟩
    · rcases ih h' with ⟨pre, post, rfl⟩
      exact ⟨y :: pre, post, rfl⟩

private theorem mem_split_order {xs : List Session} {a b : Session}
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    older xs a b ∨ older xs b a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · rcases split_mem hb' with ⟨mid, post, rfl⟩
        exact Or.inr ⟨[], mid, post, rfl⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rcases split_mem ha' with ⟨mid, post, rfl⟩
        exact Or.inl ⟨[], mid, post, rfl⟩
      · rcases ih ha' hb' with ⟨pre, mid, post, rfl⟩ | ⟨pre, mid, post, rfl⟩
        · exact Or.inl ⟨x :: pre, mid, post, rfl⟩
        · exact Or.inr ⟨x :: pre, mid, post, rfl⟩

private theorem height_lt_of_older {E : Environment} {s : Session} {xs : List Session}
    (h : Line E s xs) {a b : Session} (hold : older xs a b) : height b < height a := by
  rcases hold with ⟨pre, mid, post, rfl⟩
  have hpw := FrontierLab.Spine.Proof.strict E s _ h
  have hpw2 := (List.pairwise_append.mp hpw).2.1
  have hrel := (List.pairwise_cons.mp hpw2).1 a
  exact hrel (by simp)

theorem pathOrder : ∀ E s xs, Line E s xs → ∀ a ∈ xs, ∀ b ∈ xs,
    (older xs a b ↔ height b < height a) := by
  intro E s xs h a ha b hb
  constructor
  · exact height_lt_of_older h
  · intro hlt
    have hne : a ≠ b := by
      intro heq
      subst heq
      omega
    rcases mem_split_order ha hb hne with h1 | h2
    · exact h1
    · exfalso
      have hlt2 := height_lt_of_older h h2
      omega

theorem allDirty : ∀ E s xs, Line E s xs → active s.ledger ≠ ∅ →
    ∀ t ∈ xs, active t.ledger ≠ ∅ := by
  intro E s xs h hdirty
  induction h with
  | rootOnly =>
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    exact hdirty
  | push _ _ hact ih =>
    intro t ht
    rw [List.mem_cons] at ht
    rcases ht with rfl | ht'
    · exact hact
    · exact ih t ht'

theorem noTicket : ∀ E s xs, Line E s xs → s.ticket = none →
    ∀ t ∈ xs, t.ticket = none ∧ output E t = s.initial := by
  intro E s xs h hnone
  induction h with
  | rootOnly =>
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    refine ⟨hnone, ?_⟩
    unfold output
    rw [hnone]
  | @push _ u _ _ _ hline hacc hact ih =>
    intro t ht
    rw [List.mem_cons] at ht
    rcases ht with rfl | ht'
    · rcases Recovery.partialHidden hacc hact with ⟨htick, hout⟩
      have horig : u.initial = s.initial :=
        Recovery.origin (FrontierLab.Spine.Proof.fromRoot E s _ hline u (List.mem_cons_self ..))
      exact ⟨htick, hout.trans horig⟩
    · exact ih t ht'

private theorem retired_of_path {E : Environment} {a b : Session} {v : Nat}
    (p : Path E a b) (ha : v ∈ active a.ledger) (hb : v ∉ active b.ledger) :
    v ∈ b.ledger.history := by
  induction p with
  | root => exact absurd ha hb
  | @step u w o r _ hacc ih =>
    rw [Suite.Solution.all.integration.retirement E u o r w hacc]
    by_cases hu : v ∈ active u.ledger
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hb⟩)
    · exact Finset.mem_union_left _ (ih hu)

theorem noReturn : ∀ E s xs, Line E s xs → synced E s →
    ∀ a b c v, older xs a b → older xs b c →
    v ∈ active a.ledger → v ∉ active b.ledger → v ∉ active c.ledger := by
  intro E s xs h hsync a b c v hab hbc hva hvb
  have pab : Path E a b := FrontierLab.Spine.Proof.between E s xs h a b hab
  have pbc : Path E b c := FrontierLab.Spine.Proof.between E s xs h b c hbc
  have hbsync : synced E b :=
    FrontierLab.Spine.Proof.allSynced E s xs h hsync b (older_mem_left hbc)
  have hret : v ∈ b.ledger.history := retired_of_path pab hva hvb
  have hdisj : Disjoint (active c.ledger) b.ledger.history := Recovery.noReplay pbc hbsync
  intro hvc
  exact Finset.disjoint_left.mp hdisj hvc hret

theorem tracking : ∀ E s xs, Line E s xs → ∀ a b c x k, older xs a b → older xs b c →
    a.ledger.names x = some k → b.ledger.names x = some k ∧ c.ledger.names x = some k := by
  intro E s xs h a b c x k hab hbc hax
  have pab : Path E a b := FrontierLab.Spine.Proof.between E s xs h a b hab
  have pbc : Path E b c := FrontierLab.Spine.Proof.between E s xs h b c hbc
  have hb : b.ledger.names x = some k := Recovery.locks pab x k hax
  exact ⟨hb, Recovery.locks pbc x k hb⟩

theorem stableOrigin : ∀ E k n s es d, replay E k n (seed s) es = some d →
    ∀ t ∈ stack d, t.initial = s.initial := by
  intro E k n s es d hrep t ht
  have hline : Line E s (stack d) :=
    FrontierLab.Spine.Proof.line E k n (seed s) es d s Line.rootOnly hrep
  exact Recovery.origin (FrontierLab.Spine.Proof.fromRoot E s (stack d) hline t ht)

theorem targets : Goals :=
  ⟨FrontierLab.Spine.Proof.line,
   FrontierLab.Spine.Proof.bottom,
   FrontierLab.Spine.Proof.suffix,
   FrontierLab.Spine.Proof.strict,
   FrontierLab.Spine.Proof.bounded,
   FrontierLab.Spine.Proof.fromRoot,
   FrontierLab.Spine.Proof.between,
   FrontierLab.Spine.Proof.allSynced,
   FrontierLab.Spine.Proof.everyAncestor,
   FrontierLab.Spine.Proof.pathOrder,
   FrontierLab.Spine.Proof.allDirty,
   FrontierLab.Spine.Proof.noTicket,
   FrontierLab.Spine.Proof.noReturn,
   FrontierLab.Spine.Proof.tracking,
   FrontierLab.Spine.Proof.stableOrigin⟩

end FrontierLab.Spine.Proof
