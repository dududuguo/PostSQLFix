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

/-! ### Helper lemmas for `triangle` -/

theorem triangle_mono {a b : Nat} (h : a ≤ b) : triangle a ≤ triangle b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [triangle]; omega

theorem triangle_pred {n : Nat} (h : 0 < n) : triangle n = triangle (n - 1) + n := by
  cases n with
  | zero => omega
  | succ m => simp [triangle]

private theorem triangle_eq_pred_add (n : Nat) : triangle n = triangle (n - 1) + n := by
  cases n with
  | zero => simp [triangle]
  | succ m => simp [triangle]

/-! ### HistorySpace -/

private theorem trace_historySpace {K : Nat} {c d : Cursor Q Key}
    {es : List (Event Q Key Op Hint)} (h : Trace E (passSpec E) K c es d) :
    d.state.H.card + triangle d.state.V.card ≤
      c.state.H.card + triangle c.state.V.card := by
  induction h with
  | nil c => exact Nat.le_refl _
  | @cons c0 d0 f0 e0 es0 hs _ ih =>
    cases hs with
    | reject => exact ih
    | accept t hh w L hen ha hlt hd =>
      simp only at ih
      have h1 : (c0.state.H ∪ (c0.state.V \ w)).card ≤
          c0.state.H.card + (c0.state.V \ w).card := Finset.card_union_le _ _
      have h2 : (c0.state.V \ w).card ≤ c0.state.V.card :=
        Finset.card_le_card Finset.sdiff_subset
      have h3 : triangle w.card ≤ triangle (c0.state.V.card - 1) :=
        triangle_mono (by omega)
      have h4 : triangle c0.state.V.card =
          triangle (c0.state.V.card - 1) + c0.state.V.card :=
        triangle_pred (by omega)
      omega

theorem historySpace : HistorySpace E := by
  intro K c es d hex
  exact trace_historySpace E (execution_passTrace E hex)

/-! ### FreshKeyBound -/

private theorem trace_seen_bound {K : Nat} {c d : Cursor Q Key}
    {es : List (Event Q Key Op Hint)} (h : Trace E (passSpec E) K c es d) :
    ∀ acc : Finset Key,
      acc ⊆ seen acc es ∧
      (seen acc es).card ≤ acc.card + triangle (c.state.V.card - 1) := by
  induction h with
  | nil c =>
    intro acc
    exact ⟨subset_rfl, by simp [seen]⟩
  | @cons c0 d0 f0 e0 es0 hs _ ih =>
    intro acc
    cases hs with
    | reject => simpa [seen] using ih acc
    | accept t hh w L hen ha hlt hd =>
      simp only [seen]
      obtain ⟨hsub, hcard⟩ := ih (acc ∪ w)
      simp only at hcard
      refine ⟨Finset.subset_union_left.trans hsub, ?_⟩
      have hu : (acc ∪ w).card ≤ acc.card + w.card := Finset.card_union_le acc w
      have htri : triangle w.card = triangle (w.card - 1) + w.card :=
        triangle_eq_pred_add w.card
      have hmono : triangle w.card ≤ triangle (c0.state.V.card - 1) :=
        triangle_mono (by omega)
      omega

theorem freshKeyBound : FreshKeyBound E := by
  intro K q v es d _ hex
  obtain ⟨hsub, hcard⟩ := trace_seen_bound E (execution_passTrace E hex) v
  simp only [init] at hcard
  have hsdiff := Finset.card_sdiff_add_card_inter (seen v es) v
  rw [Finset.inter_eq_right.2 hsub] at hsdiff
  omega

/-! ### NoCommitCycle -/

private theorem trace_state_eq_of_countAccept_zero {K : Nat} {c d : Cursor Q Key}
    {es : List (Event Q Key Op Hint)} (h : Trace E (passSpec E) K c es d)
    (h0 : countAccept es = 0) : d.state = c.state := by
  induction h with
  | nil c => rfl
  | cons hs _ ih =>
    rw [countAccept_cons] at h0
    cases hs with
    | reject => exact ih (by simpa using h0)
    | accept => simp at h0

theorem noCommitCycle : NoCommitCycle E := by
  intro K c es d hwf hex
  have ht := execution_passTrace E hex
  constructor
  · intro hq
    have hbound := (traceBound E (passSpec E) K c es d ht).2
    have hwfd := (trace_wf E (passSpec E) ht hwf).1
    have hV : d.state.V = c.state.V := by
      have h1 := hwfd.1
      rw [hq, hwf.1] at h1
      exact Option.some.inj h1.symm
    rw [hV] at hbound
    omega
  · intro h0
    exact congrArg State.q (trace_state_eq_of_countAccept_zero E ht h0)

/-! ### CommitDeterminism -/

private theorem trace_commitDeterminism_aux {k l : Nat} :
    ∀ (n : Nat) (a b c d : Cursor Q Key) (xs ys : List (Event Q Key Op Hint)),
      xs.length + ys.length ≤ n →
      a.state = b.state →
      Trace E (passSpec E) k a xs c →
      Trace E (passSpec E) l b ys d →
      commits xs = commits ys →
      c.state = d.state := by
  intro n
  induction n with
  | zero =>
    intro a b c d xs ys hlen hst hx hy _
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hys : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs; subst hys
    cases hx; cases hy
    exact hst
  | succ n ih =>
    intro a b c d xs ys hlen hst hx hy hcom
    cases hx with
    | nil =>
      cases hy with
      | nil => exact hst
      | cons hy1 hy2 =>
        cases hy1 with
        | reject =>
          exact ih a ⟨b.state, b.j + 1⟩ a d [] _ (by simp at hlen ⊢; omega) hst (Trace.nil a) hy2
            (by simpa [commits] using hcom)
        | accept => simp [commits] at hcom
    | @cons _ a' _ ex xs' hx1 hx2 =>
      cases hx1 with
      | reject =>
        exact ih ⟨a.state, a.j + 1⟩ b c d xs' ys (by simp at hlen ⊢; omega) hst hx2 hy
          (by simpa [commits] using hcom)
      | accept t1 h1 w1 L1 hen1 ha1 hlt1 hd1 hne1 hauth1 hloc1 =>
        cases hy with
        | nil => simp [commits] at hcom
        | @cons _ b' _ ey ys' hy1 hy2 =>
          cases hy1 with
          | reject =>
            exact ih a ⟨b.state, b.j + 1⟩ c d _ ys' (by simp at hlen ⊢; omega) hst
              (Trace.cons (Step.accept a t1 h1 w1 L1 hen1 ha1 hlt1 hd1 hne1 hauth1 hloc1) hx2)
              hy2 (by simpa [commits] using hcom)
          | accept t2 h2 w2 L2 hen2 ha2 hlt2 hd2 hne2 hauth2 hloc2 =>
            simp only [commits, List.filterMap_cons, List.cons.injEq] at hcom
            obtain ⟨rfl, hcom'⟩ := hcom
            rw [ha1] at ha2
            cases ha2
            exact ih _ _ c d xs' ys' (by simp at hlen ⊢; omega) (by simp [hst]) hx2 hy2 hcom'

theorem commitDeterminism : CommitDeterminism E := by
  intro k l a b c d xs ys hst hx hy hcom
  exact trace_commitDeterminism_aux E (xs.length + ys.length) a b c d xs ys
    (Nat.le_refl _) hst (execution_passTrace E hx) (execution_passTrace E hy) hcom

end PostSQLFix.Extensions.Proofs
