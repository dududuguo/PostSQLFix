import FrontierLab.Replay
set_option autoImplicit false
namespace FrontierLab.Replay.Proof
open Suite PostSQLFix.Transport Recovery

private theorem replay_nil (E : Environment) (k : Keys) (n : Nat) (c : Checkpoint) :
    replay E k n c [] = some c := rfl

private theorem replay_cons (E : Environment) (k : Keys) (n : Nat) (c : Checkpoint)
    (e : Event) (xs : List Event) :
    replay E k n c (e :: xs) = (step E k n c e).bind (fun u => replay E k n u xs) := rfl

theorem one : ∀ E k n c e d, step E k n c e = some d ↔ Proper E k n c e d := by
  intro E k n c e d
  unfold step Proper Authentic
  simp only [guard, pure, bind, Option.bind_eq_some_iff,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, _, h2, h3⟩
    split at h1
    · rename_i hcond1
      split at h2
      · rename_i hcond2
        rcases hcond1 with ⟨⟨hs, hn⟩, hsrc⟩
        rcases hcond2 with ⟨hact, hcnt⟩
        refine ⟨hs, hn, hsrc, hact, hcnt, ?_⟩
        cases hg : e.grant with
        | none =>
          rw [hg] at h3
          simp only [Option.some.injEq] at h3
          exact ⟨none, Or.inl ⟨rfl, rfl⟩, h3.symm⟩
        | some a =>
          rw [hg] at h3
          simp only [Option.bind_eq_some_iff] at h3
          rcases h3 with ⟨_, hd, t, hacc, _, hactt, hret⟩
          split at hd
          · rename_i hdraft
            split at hactt
            · rename_i hactt'
              simp only [Option.some.injEq] at hret
              exact ⟨some t, Or.inr ⟨a, t, rfl, hdraft, rfl, hacc, hactt'⟩, hret.symm⟩
            · simp at hactt
          · simp at hd
      · simp at h2
    · simp at h1
  · rintro ⟨hs, hn, hsrc, hact, hcnt, child, hauth, rfl⟩
    refine ⟨(), ?_, (), ?_, ?_⟩
    · rw [if_pos ⟨⟨hs, hn⟩, hsrc⟩]
    · rw [if_pos ⟨hact, hcnt⟩]
    · rcases hauth with ⟨hg, rfl⟩ | ⟨a, t, hg, hdraft, rfl, hacc, hactt⟩
      · rw [hg]
      · rw [hg]
        simp only [Option.bind_eq_some_iff]
        refine ⟨(), ?_, t, hacc, (), ?_, rfl⟩
        · rw [if_pos hdraft]
        · rw [if_pos hactt]

theorem exact : ∀ E k n c xs d, replay E k n c xs = some d ↔ Log E k n c xs d := by
  intro E k n c xs
  induction xs generalizing c with
  | nil =>
    intro d
    rw [replay_nil, Option.some.injEq]
    constructor
    · intro h
      subst h
      exact Log.nil c
    · intro h
      cases h
      rfl
  | cons e xs ih =>
    intro d
    rw [replay_cons, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u, hstep, hrest⟩
      exact Log.cons ((one E k n c e u).mp hstep) ((ih u d).mp hrest)
    · intro h
      cases h with
      | cons hp hl =>
        exact ⟨_, (one E k n c e _).mpr hp, (ih _ d).mpr hl⟩

theorem split : ∀ E k n c xs ys f, replay E k n c (xs ++ ys) = some f ↔
    ∃ d, replay E k n c xs = some d ∧ replay E k n d ys = some f := by
  intro E k n c xs ys f
  unfold replay
  simp only [List.foldlM_append, bind, Option.bind_eq_some_iff]

theorem failClosed : ∀ E k n c xs ys, replay E k n c xs = none → replay E k n c (xs ++ ys) = none := by
  intro E k n c xs ys h
  unfold replay at h ⊢
  rw [List.foldlM_append, h]
  rfl

theorem locate : ∀ E k n c xs, replay E k n c xs = none →
    ∃ pre e post d, xs = pre ++ e::post ∧ replay E k n c pre = some d ∧ step E k n d e = none := by
  intro E k n c xs
  induction xs generalizing c with
  | nil =>
    intro h
    rw [replay_nil] at h
    cases h
  | cons e xs ih =>
    intro h
    rw [replay_cons] at h
    cases hs : step E k n c e with
    | none =>
      exact ⟨[], e, xs, c, rfl, rfl, hs⟩
    | some u =>
      rw [hs, Option.bind_some] at h
      rcases ih u h with ⟨pre, e', post, d, hxs, hpre, hnone⟩
      refine ⟨e :: pre, e', post, d, by rw [hxs]; rfl, ?_, hnone⟩
      rw [replay_cons, hs, Option.bind_some]
      exact hpre

theorem source : ∀ E k n c e d, step E k n c e = some d →
    e.source = c.tip.current ∧ e.state = c.parents.length ∧ e.number = c.cursor+1 := by
  intro E k n c e d h
  rcases (one E k n c e d).mp h with ⟨hs, hn, hsrc, _, _, _⟩
  exact ⟨hsrc, hs, hn⟩

theorem refuse : ∀ E k n c e d, step E k n c e = some d → e.grant = none →
    d.tip = c.tip ∧ d.parents = c.parents ∧ d.cursor = c.cursor+1 := by
  intro E k n c e d h hg
  rcases (one E k n c e d).mp h with ⟨_, _, _, _, _, child, hauth, rfl⟩
  rcases hauth with ⟨_, rfl⟩ | ⟨a, _, hg', _⟩
  · exact ⟨rfl, rfl, rfl⟩
  · rw [hg] at hg'
    cases hg'

theorem commitStep : ∀ E k n c e d a, step E k n c e = some d → e.grant = some a →
    accept E c.tip a.offer a.proofOfRun = some d.tip ∧ d.parents = c.tip::c.parents ∧
    d.cursor = 0 ∧ active d.tip.ledger ≠ ∅ ∧ d.tip.ticket = none := by
  intro E k n c e d a h hg
  rcases (one E k n c e d).mp h with ⟨_, _, _, _, _, child, hauth, rfl⟩
  rcases hauth with ⟨hg', _⟩ | ⟨a', t, hg', _, rfl, hacc, hact⟩
  · rw [hg] at hg'
    cases hg'
  · rw [hg] at hg'
    cases hg'
    exact ⟨hacc, rfl, rfl, hact, (Recovery.partialHidden hacc hact).1⟩

private theorem advance_charges (k : Keys) (c : Checkpoint) (e : Event) (child : Option Session) :
    (advance k c e child).charges = c.charges ++ [k.state c.tip.current] := by
  cases child <;> rfl

private theorem advance_seen (k : Keys) (c : Checkpoint) (e : Event) (child : Option Session) :
    (advance k c e child).seen = c.seen ++ note k c.tip e := by
  cases child <;> rfl

theorem evidence : ∀ E k n c xs d, replay E k n c xs = some d →
    d.charges = c.charges ++ counts k xs ∧ d.seen = c.seen ++ edges k xs := by
  intro E k n c xs
  induction xs generalizing c with
  | nil =>
    intro d h
    rw [replay_nil, Option.some.injEq] at h
    subst h
    simp [counts, edges]
  | cons e xs ih =>
    intro d h
    rw [replay_cons, Option.bind_eq_some_iff] at h
    rcases h with ⟨u, hstep, hrest⟩
    rcases (one E k n c e u).mp hstep with ⟨_, _, hsrc, _, _, child, _, rfl⟩
    rcases ih (advance k c e child) d hrest with ⟨hch, hsn⟩
    rw [advance_charges] at hch
    rw [advance_seen] at hsn
    constructor
    · rw [hch, ← hsrc]
      simp [counts, List.append_assoc]
    · rw [hsn]
      have hnote : note k c.tip e = e.draft.toList.map (fun t => (k.state e.source, k.edit t)) := by
        unfold note edge
        rw [hsrc]
      rw [hnote]
      simp [edges, List.append_assoc]

theorem exactLength : ∀ E k n c xs d, replay E k n c xs = some d →
    d.charges.length = c.charges.length + xs.length ∧
    d.parents.length = c.parents.length + (xs.filter fun e => e.grant.isSome).length := by
  intro E k n c xs
  induction xs generalizing c with
  | nil =>
    intro d h
    rw [replay_nil, Option.some.injEq] at h
    subst h
    simp
  | cons e xs ih =>
    intro d h
    rw [replay_cons, Option.bind_eq_some_iff] at h
    rcases h with ⟨u, hstep, hrest⟩
    rcases ih u d hrest with ⟨hcl, hpl⟩
    rcases (one E k n c e u).mp hstep with ⟨_, _, _, _, _, child, hauth, rfl⟩
    have hchlen : (advance k c e child).charges.length = c.charges.length + 1 := by
      rw [advance_charges, List.length_append, List.length_singleton]
    rcases hauth with ⟨hg, rfl⟩ | ⟨a, t, hg, _, rfl, _, _⟩
    · simp only [hg, List.filter_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] at hcl hpl ⊢
      have hpar : (advance k c e none).parents = c.parents := rfl
      rw [hpar] at hpl
      omega
    · simp only [hg, List.filter_cons, Option.isSome_some, ↓reduceIte,
        List.length_cons] at hcl hpl ⊢
      have hpar : (advance k c e (some t)).parents.length = c.parents.length + 1 := rfl
      rw [hpar] at hpl
      omega

private theorem cap_aux {E k n c xs d} (h : replay E k n c xs = some d)
    (hc : ∀ i, c.charges.count i ≤ n) : ∀ i, d.charges.count i ≤ n := by
  induction xs generalizing c with
  | nil =>
    rw [replay_nil, Option.some.injEq] at h
    subst h
    exact hc
  | cons e xs ih =>
    rw [replay_cons, Option.bind_eq_some_iff] at h
    rcases h with ⟨u, hstep, hrest⟩
    rcases (one E k n c e u).mp hstep with ⟨_, _, _, _, hcnt, child, _, rfl⟩
    apply ih hrest
    intro i
    rw [advance_charges, List.count_append, List.count_singleton]
    by_cases hi : k.state c.tip.current = i
    · subst hi
      simp only [beq_self_eq_true, ↓reduceIte]
      omega
    · have hne : (k.state c.tip.current == i) = false := beq_false_of_ne hi
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hc i

theorem cap : ∀ E k n s xs d, replay E k n (seed s) xs = some d →
    ∀ i, d.charges.count i ≤ n := by
  intro E k n s xs d h
  exact cap_aux h (fun _ => Nat.zero_le n)

theorem rejectErasure : ∀ E k n c xs d, replay E k n c xs = some d →
    (∀ e ∈ xs, e.grant = none) →
    d.tip = c.tip ∧ d.parents = c.parents ∧ d.cursor = c.cursor + xs.length := by
  intro E k n c xs
  induction xs generalizing c with
  | nil =>
    intro d h _
    rw [replay_nil, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | cons e xs ih =>
    intro d h hall
    rw [replay_cons, Option.bind_eq_some_iff] at h
    rcases h with ⟨u, hstep, hrest⟩
    have hg : e.grant = none := hall e (List.mem_cons_self ..)
    rcases refuse E k n c e u hstep hg with ⟨htip, hpar, hcur⟩
    rcases ih u d hrest (fun e' he' => hall e' (List.mem_cons_of_mem _ he')) with ⟨ht2, hp2, hc2⟩
    refine ⟨ht2.trans htip, hp2.trans hpar, ?_⟩
    rw [hc2, hcur, List.length_cons]
    omega

theorem noEarlyTerminal : ∀ E k n c e a t, e.grant = some a →
    accept E c.tip a.offer a.proofOfRun = some t → active t.ledger = ∅ →
    step E k n c e = none := by
  intro E k n c e a t hg hacc hclean
  cases h : step E k n c e with
  | none => rfl
  | some d =>
    exfalso
    rcases commitStep E k n c e d a h hg with ⟨hacc', _, _, hact, _⟩
    rw [hacc] at hacc'
    cases hacc'
    exact hact hclean

private theorem replay_rebound {E k n m c xs d} (h : replay E k n c xs = some d)
    (hm : ∀ i, d.charges.count i ≤ m) : replay E k m c xs = some d := by
  induction xs generalizing c with
  | nil =>
    rw [replay_nil] at h ⊢
    exact h
  | cons e xs ih =>
    rw [replay_cons, Option.bind_eq_some_iff] at h ⊢
    rcases h with ⟨u, hstep, hrest⟩
    have hrest' : replay E k m u xs = some d := ih hrest
    refine ⟨u, ?_, hrest'⟩
    rcases (one E k n c e u).mp hstep with ⟨hs, hn, hsrc, hact, _, child, hauth, hu⟩
    have hev := (evidence E k n u xs d hrest).1
    have hcntm : c.charges.count (k.state c.tip.current) < m := by
      have hdm := hm (k.state c.tip.current)
      rw [hev, hu, advance_charges, List.count_append, List.count_append,
        List.count_singleton_self] at hdm
      omega
    exact (one E k m c e u).mpr ⟨hs, hn, hsrc, hact, hcntm, child, hauth, hu⟩

theorem replayInvariant : ∀ E k n m s xs d, replay E k n (seed s) xs = some d →
    (replay E k m (seed s) xs = some d ↔ ∀ i, d.charges.count i ≤ m) := by
  intro E k n m s xs d h
  constructor
  · intro hm
    exact FrontierLab.Replay.Proof.cap E k m s xs d hm
  · intro hm
    exact replay_rebound h hm

private theorem changeKey_aux {E k k' n c xs d} (s' : List (Nat × Nat))
    (h : replay E k n c xs = some d)
    (heq : ∀ e ∈ xs, k'.state e.source = k.state e.source) :
    replay E k' n {c with seen := s'} xs = some {d with seen := s' ++ edges k' xs} := by
  induction xs generalizing c s' with
  | nil =>
    rw [replay_nil, Option.some.injEq] at h
    rw [replay_nil]
    subst h
    simp [edges]
  | cons e xs ih =>
    rw [replay_cons, Option.bind_eq_some_iff] at h ⊢
    rcases h with ⟨u, hstep, hrest⟩
    rcases (one E k n c e u).mp hstep with ⟨hs, hn, hsrc, hact, hcnt, child, hauth, hu⟩
    have hk : k'.state c.tip.current = k.state c.tip.current := by
      rw [← hsrc]
      exact heq e (List.mem_cons_self ..)
    let c' : Checkpoint := {c with seen := s'}
    have hstep' : step E k' n c' e = some (advance k' c' e child) := by
      apply (one E k' n c' e (advance k' c' e child)).mpr
      refine ⟨hs, hn, hsrc, hact, ?_, child, hauth, rfl⟩
      simpa [c', hk] using hcnt
    have hu' : advance k' c' e child = {u with seen := s' ++ note k' c.tip e} := by
      rw [hu]
      cases child <;> simp [advance, c', hk]
    refine ⟨advance k' c' e child, hstep', ?_⟩
    rw [hu']
    have hih := ih (s' ++ note k' c.tip e) hrest (fun e' he' => heq e' (List.mem_cons_of_mem _ he'))
    have hnote : note k' c.tip e = e.draft.toList.map (fun t => (k'.state e.source, k'.edit t)) := by
      unfold note edge
      rw [hsrc]
    rw [hih]
    congr 1
    simp [edges, hnote, List.append_assoc]

theorem changeKey : ∀ E k k' n s xs d, replay E k n (seed s) xs = some d →
    (∀ e ∈ xs, k'.state e.source = k.state e.source) →
    replay E k' n (seed s) xs = some {d with seen := edges k' xs} := by
  intro E k k' n s xs d h heq
  simpa [seed] using changeKey_aux (k' := k') [] h heq

theorem targets : Goals :=
  ⟨FrontierLab.Replay.Proof.one,
   FrontierLab.Replay.Proof.exact,
   FrontierLab.Replay.Proof.split,
   FrontierLab.Replay.Proof.failClosed,
   FrontierLab.Replay.Proof.locate,
   FrontierLab.Replay.Proof.source,
   FrontierLab.Replay.Proof.refuse,
   FrontierLab.Replay.Proof.commitStep,
   FrontierLab.Replay.Proof.evidence,
   FrontierLab.Replay.Proof.exactLength,
   FrontierLab.Replay.Proof.cap,
   FrontierLab.Replay.Proof.rejectErasure,
   FrontierLab.Replay.Proof.noEarlyTerminal,
   FrontierLab.Replay.Proof.replayInvariant,
   FrontierLab.Replay.Proof.changeKey⟩

end FrontierLab.Replay.Proof
