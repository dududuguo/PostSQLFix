import PostSQLFix
import Proofs.Gate
import Proofs.Run
import Proofs.Safety
import Extensions.Monitor
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Extensions.Proofs
open PostSQLFix PostSQLFix.Proofs PostSQLFix.Extensions
variable {Q Key Op Hint : Type} [DecidableEq Key] [DecidableEq Op] (E : Env Q Key Op Hint)

theorem permits_iff (s : State Q Key) (t : Q) (h : Hint) :
    permits E s (.candidate t h) ↔ ∃ w, feasible E s.q s.V t h w ∧ Disjoint w s.H := by
  constructor
  · rintro ⟨L, t', hg⟩
    obtain ⟨tq, h', w, hr, ha, hlt, hd, hmem, hpass, -⟩ := gate_eq_accept E hg
    simp only [Reply.candidate.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨w, ⟨ha, hlt, L, hmem, hpass⟩, hd⟩
  · rintro ⟨w, ⟨ha, hlt, hM⟩, hd⟩
    obtain ⟨L, hg⟩ := gate_accepts_of E ha hlt hd hM
    exact ⟨L, _, hg⟩

theorem not_permits_invalid (s : State Q Key) : ¬ permits E s .invalid := by
  rintro ⟨L, t, hg⟩
  simp [gate] at hg

theorem historyDistinguishability : HistoryDistinguishability E := by
  intro q v h₁ h₂ _ _ _
  constructor
  · intro hperm t h w hf
    constructor
    · intro hd1
      have hp1 : permits E ⟨q, v, h₁⟩ (.candidate t h) :=
        (permits_iff E ⟨q, v, h₁⟩ t h).2 ⟨w, hf, hd1⟩
      obtain ⟨w', hf', hd2⟩ := (permits_iff E ⟨q, v, h₂⟩ t h).1 ((hperm _).1 hp1)
      have hw : w' = w := Option.some.inj (hf'.1.symm.trans hf.1)
      exact hw ▸ hd2
    · intro hd2
      have hp2 : permits E ⟨q, v, h₂⟩ (.candidate t h) :=
        (permits_iff E ⟨q, v, h₂⟩ t h).2 ⟨w, hf, hd2⟩
      obtain ⟨w', hf', hd1⟩ := (permits_iff E ⟨q, v, h₁⟩ t h).1 ((hperm _).2 hp2)
      have hw : w' = w := Option.some.inj (hf'.1.symm.trans hf.1)
      exact hw ▸ hd1
  · intro hdisj r
    cases r with
    | invalid =>
      simp [not_permits_invalid]
    | candidate t h =>
      rw [permits_iff E ⟨q, v, h₁⟩ t h, permits_iff E ⟨q, v, h₂⟩ t h]
      constructor
      · rintro ⟨w, hf, hd⟩
        exact ⟨w, hf, (hdisj t h w hf).1 hd⟩
      · rintro ⟨w, hf, hd⟩
        exact ⟨w, hf, (hdisj t h w hf).2 hd⟩

private lemma disjoint_erase_and_not_disjoint_iff {w H : Finset Key} {x : Key} :
    (Disjoint w (H.erase x) ∧ ¬ Disjoint w H) ↔ w ∩ H = {x} := by
  constructor
  · rintro ⟨hd, hnd⟩
    rw [Finset.disjoint_iff_inter_eq_empty] at hnd
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hnd
    have hmem : ∀ z, z ∈ w ∩ H → z = x := by
      intro z hz
      by_contra hne
      obtain ⟨hzw, hzH⟩ := Finset.mem_inter.1 hz
      exact Finset.disjoint_left.1 hd hzw (Finset.mem_erase.2 ⟨hne, hzH⟩)
    rw [hmem y hy] at hy
    ext z
    simp only [Finset.mem_singleton]
    exact ⟨hmem z, fun h => h ▸ hy⟩
  · intro heq
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hzw hzH
      obtain ⟨hne, hzH'⟩ := Finset.mem_erase.1 hzH
      have hzin : z ∈ w ∩ H := Finset.mem_inter.2 ⟨hzw, hzH'⟩
      rw [heq, Finset.mem_singleton] at hzin
      exact hne hzin
    · rw [Finset.disjoint_iff_inter_eq_empty, heq]
      exact Finset.singleton_ne_empty x

theorem essentialKey : EssentialKey E := by
  intro s x _ _
  constructor
  · rintro ⟨r, hp1, hp2⟩
    cases r with
    | invalid => exact (not_permits_invalid E _ hp1).elim
    | candidate t h =>
      obtain ⟨w, hf, hd1⟩ := (permits_iff E { s with H := s.H.erase x } t h).1 hp1
      have hnd : ¬ Disjoint w s.H := fun hd2 =>
        hp2 ((permits_iff E s t h).2 ⟨w, hf, hd2⟩)
      exact ⟨t, h, w, hf, disjoint_erase_and_not_disjoint_iff.1 ⟨hd1, hnd⟩⟩
  · rintro ⟨t, h, w, hf, heq⟩
    obtain ⟨hd1, hnd⟩ := disjoint_erase_and_not_disjoint_iff.2 heq
    refine ⟨.candidate t h, (permits_iff E { s with H := s.H.erase x } t h).2 ⟨w, hf, hd1⟩, ?_⟩
    intro hp
    obtain ⟨w', hf', hd'⟩ := (permits_iff E s t h).1 hp
    have hw : w' = w := Option.some.inj (hf'.1.symm.trans hf.1)
    exact hnd (hw ▸ hd')

private lemma followAfter_tail (P : Proposer Q Key Op Hint) (c0 : Cursor Q Key)
    (pre : List (Event Q Key Op Hint)) (e : Event Q Key Op Hint)
    (log : List (Event Q Key Op Hint))
    (h : FollowAfter P c0 pre (e :: log)) :
    FollowAfter P c0 (pre ++ [e]) log := by
  intro pre' e' post' hlog
  have := h (e :: pre') e' post' (by simp [hlog])
  simpa [List.append_assoc] using this

private lemma execution_prefix {k l : Nat} (hkl : k ≤ l)
    (P : Proposer Q Key Op Hint) (c0 : Cursor Q Key) {tag2 : Tag} {d2 : Cursor Q Key}
    {c d1 : Cursor Q Key} {es1 : List (Event Q Key Op Hint)}
    (hex1 : Execution E k c es1 d1) :
    ∀ {pre es2 : List (Event Q Key Op Hint)},
      pre.foldl recordedNext c0 = c →
      FollowAfter P c0 pre es1 →
      Execution E l c es2 d2 →
      FollowAfter P c0 pre es2 →
      Terminal l d2 tag2 →
      ∃ suffix, es2 = es1 ++ suffix ∧ Execution E l d1 suffix d2 := by
  induction hex1 with
  | nil c =>
    intro pre es2 _ _ hex2 _ _
    exact ⟨es2, rfl, hex2⟩
  | @cons c d d1 e es1' hen1 hadv1 _ ih =>
    intro pre es2 hfold hfol1 hex2 hfol2 hterm2
    have hen_l : Enabled l c := ⟨hen1.1, Nat.lt_of_lt_of_le hen1.2 hkl⟩
    cases hex2 with
    | nil =>
      exfalso
      rcases hterm2 with ⟨-, hV⟩ | ⟨-, -, hj⟩
      · exact hen_l.1 hV
      · have := hen_l.2; omega
    | @cons _ d' _ e2 es2' _ hadv2 rest2 =>
      have he1 : e.reply = P c pre := by
        simpa [hfold] using hfol1 [] e es1' rfl
      have he2 : e2.reply = P c pre := by
        simpa [hfold] using hfol2 [] e2 es2' rfl
      have hrep : e2.reply = e.reply := he2.trans he1.symm
      rw [hrep, hadv1] at hadv2
      simp only [Prod.mk.injEq] at hadv2
      obtain ⟨rfl, rfl⟩ := hadv2
      have hstep1 := advance_step E (passSpec E) (fun _ _ _ h => h) hen1 hadv1
      have hnext := step_next E (passSpec E) hstep1.2
      have hfold' : (pre ++ [e]).foldl recordedNext c0 = d := by
        rw [List.foldl_append, hfold]
        simpa using hnext
      obtain ⟨suffix, hsuf, hex_suf⟩ :=
        ih hfold' (followAfter_tail P c0 pre e es1' hfol1) rest2
          (followAfter_tail P c0 pre e es2' hfol2) hterm2
      exact ⟨suffix, by simp [hsuf], hex_suf⟩

private lemma execution_of_V_empty {K : Nat} {c d : Cursor Q Key}
    {es : List (Event Q Key Op Hint)}
    (hex : Execution E K c es d) (hV : c.state.V = ∅) :
    es = [] ∧ d = c := by
  cases hex with
  | nil => exact ⟨rfl, rfl⟩
  | cons hen _ _ => exact (hen.1 hV).elim

theorem budgetExtension : BudgetExtension E := by
  intro k l q P z hkl hz
  cases hq : E.analyze q with
  | none => simp [run, hq] at hz
  | some v =>
    obtain ⟨z1, hz1, hex1, hfol1, hterm1⟩ := run_spec E k q v P hq
    rw [hz] at hz1
    cases hz1
    obtain ⟨z2, hz2, hex2, hfol2, hterm2⟩ := run_spec E l q v P hq
    obtain ⟨suffix, hsuf, hex_suf⟩ :=
      execution_prefix E hkl P (init q v) hex1 rfl ((follow_iff P _ _).1 hfol1)
        hex2 ((follow_iff P _ _).1 hfol2) hterm2
    refine ⟨z2, hz2, ⟨suffix, hsuf, hex_suf⟩, ?_⟩
    intro hclean
    have hV : z.last.state.V = ∅ := by
      rcases hterm1 with ⟨-, hV⟩ | ⟨htag, -⟩
      · exact hV
      · rw [hclean] at htag; cases htag
    obtain ⟨rfl, hlast⟩ := execution_of_V_empty E hex_suf hV
    have hlog : z2.log = z.log := by simpa using hsuf
    have htag2 : z2.tag = .clean := by
      rcases hterm2 with ⟨htag2, -⟩ | ⟨-, hVne, -⟩
      · exact htag2
      · rw [hlast] at hVne; exact (hVne hV).elim
    cases z; cases z2
    simp_all

end PostSQLFix.Extensions.Proofs
