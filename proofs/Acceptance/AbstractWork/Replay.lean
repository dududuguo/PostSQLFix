import Monitor
set_option autoImplicit false

/- Control flow of AC.replay on one offer, stated with explicit branches. -/
namespace AbstractWork.Replay
open AC

variable {Q A F : Type} [DecidableEq F]

def bump (p : Point Q F) : Point Q F := {p with retries := p.retries+1, spent := p.spent+1}

def advance (p : Point Q F) (t : Q) (old next : List F) : Point Q F :=
  ⟨t,p.retired ++ old.filter (fun f => !next.contains f),p.commits+1,0,p.spent+1⟩

def bad (e : Services Q A F) (p : Point Q F) (old next : List F) (a : A) : Bool :=
  next.length ≥ old.length || next.any (fun f => p.retired.contains f) ||
    !e.edit p.here a || !e.links p.here a

variable (j : Job Q A) (e : Services Q A F) (p : Point Q F) (old : List F) (a : A) (rest : List A)

theorem stop (h : j.k ≤ p.retries ∨ j.limit ≤ p.spent) : replay j e p old (a::rest) = none := by
  rcases h with h | h <;> simp [replay, h]

theorem not_current (hk : p.retries < j.k) (hl : p.spent < j.limit) (h : e.current p a = false) :
    replay j e p old (a::rest) = replay j e (bump p) old rest := by
  simp [replay, Nat.not_le.2 hk, Nat.not_le.2 hl, h, bump]

theorem no_report (hk : p.retries < j.k) (hl : p.spent < j.limit) (h : e.current p a = true)
    (hn : e.analyze (j.target a) = none) :
    replay j e p old (a::rest) = replay j e (bump p) old rest := by
  simp [replay, Nat.not_le.2 hk, Nat.not_le.2 hl, h, hn, bump]

theorem rejected (hk : p.retries < j.k) (hl : p.spent < j.limit) (_h : e.current p a = true)
    (reports : List F) (hn : e.analyze (j.target a) = some reports)
    (hb : bad e p old reports.eraseDups a = true) :
    replay j e p old (a::rest) = replay j e (bump p) old rest := by
  simp only [bad] at hb
  rw [replay]
  dsimp only
  split
  · rename_i hc
    simp at hc
    omega
  · split
    · rfl
    · split
      · rfl
      · rename_i reports' hn'
        rw [hn] at hn'
        cases hn'
        split
        · rfl
        · rename_i hc
          rw [hb] at hc
          exact absurd rfl hc

theorem continues (hk : p.retries < j.k) (hl : p.spent < j.limit) (h : e.current p a = true)
    (reports : List F) (hn : e.analyze (j.target a) = some reports)
    (hb : bad e p old reports.eraseDups a = false) (hne : reports ≠ []) :
    replay j e p old (a::rest) =
      replay j e (advance p (j.target a) old reports.eraseDups) reports.eraseDups rest := by
  have hne' : reports.eraseDups.isEmpty = false := by
    cases reports with
    | nil => exact absurd rfl hne
    | cons f l => simp [List.eraseDups_cons]
  simp only [bad] at hb
  rw [replay]
  dsimp only
  split
  · rename_i hc
    simp at hc
    omega
  · split
    · rename_i hc
      rw [h] at hc
      cases hc
    · split
      · rename_i hn'
        rw [hn] at hn'
        cases hn'
      · rename_i reports' hn'
        rw [hn] at hn'
        cases hn'
        split
        · rename_i hc
          rw [hb] at hc
          cases hc
        · split
          · rfl
          · rename_i hc
            rw [hne'] at hc
            exact absurd rfl hc

theorem finishes (hk : p.retries < j.k) (hl : p.spent < j.limit) (h : e.current p a = true)
    (hn : e.analyze (j.target a) = some [])
    (hb : bad e p old [] a = false) :
    replay j e p old (a::rest) =
      if j.text (j.target a) != j.original &&
          e.executed (advance p (j.target a) old []) (j.text (j.target a))
      then some (j.text (j.target a)) else replay j e (bump p) old rest := by
  replace hb : bad e p old ([] : List F).eraseDups a = false := hb
  simp only [bad] at hb
  rw [replay]
  dsimp only
  split
  · rename_i hc
    simp at hc
    omega
  · split
    · rename_i hc
      rw [h] at hc
      cases hc
    · split
      · rename_i hn'
        rw [hn] at hn'
        cases hn'
      · rename_i reports' hn'
        rw [hn] at hn'
        cases hn'
        split
        · rename_i hc
          rw [hb] at hc
          cases hc
        · split
          · rename_i hc
            simp at hc
          · rfl

end AbstractWork.Replay
