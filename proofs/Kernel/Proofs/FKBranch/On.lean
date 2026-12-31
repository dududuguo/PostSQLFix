import FKBranchTargets
set_option autoImplicit false
namespace PostSQLFix.FKBranch.OnProofs
open PostSQLFix PostSQLFix.FKBranch PostSQLFix.ScopeCTE.Scope

private lemma hits_append (b₁ b₂ : Block) (a : String) :
    hits (b₁ ++ b₂) a = hits b₁ a ++ hits b₂ a := by
  simp [hits, List.filter_append]

private lemma hits_take_eq_nil {b : Block} {a : String} {k : Nat}
    (h : hits b a = []) : hits (b.take k) a = [] := by
  simp only [hits, List.filter_eq_nil_iff] at h ⊢
  intro p hp
  exact h p (List.mem_of_mem_take hp)

private lemma hits_drop_eq_nil {b : Block} {a : String} {k : Nat}
    (h : hits b a = []) : hits (b.drop k) a = [] := by
  simp only [hits, List.filter_eq_nil_iff] at h ⊢
  intro p hp
  exact h p (List.mem_of_mem_drop hp)

private lemma resolve_congr {a c : String} {b b' : Block}
    (h : hits b a = hits b' a) :
    ∀ inner outer,
      resolve a c (inner ++ b :: outer) = resolve a c (inner ++ b' :: outer) := by
  intro inner outer
  induction inner with
  | nil =>
    simp [resolve, h]
  | cons x xs ih =>
    simp only [List.cons_append, resolve]
    cases hits x a with
    | nil => exact ih
    | cons _ tail =>
      cases tail <;> rfl

theorem onCut : OnCut := by
  intro s hval
  constructor
  · intro hlt
    have hlen : (s.block.take s.before).length = s.before := by
      rw [List.length_take, Nat.min_eq_left hval.1]
    have hlen2 : (s.block.take s.before ++ s.extra).length = s.before + s.extra.length := by
      rw [List.length_append, hlen]
    unfold Site.now Site.chain Site.old
    rw [if_pos hlt]
    rw [List.take_append]
    rw [List.take_of_length_le (by omega : (s.block.take s.before ++ s.extra).length ≤ s.through + s.extra.length)]
    rw [hlen2]
    have harith : s.through + s.extra.length - (s.before + s.extra.length) = s.through - s.before := by
      omega
    rw [harith, List.drop_take]
  · intro hle
    have hnot : ¬ s.before < s.through := by omega
    have hlen : (s.block.take s.before).length = s.before := by
      rw [List.length_take, Nat.min_eq_left hval.1]
    unfold Site.now Site.chain Site.old
    rw [if_neg hnot, List.append_assoc]
    rw [List.take_append_of_le_length (by omega : s.through ≤ (s.block.take s.before).length)]
    rw [List.take_take, Nat.min_eq_left hle]

theorem onFresh : OnFresh := by
  intro s inner outer a c hval hextra
  apply resolve_congr
  by_cases hlt : s.before < s.through
  · rw [(onCut s hval).1 hlt]
    rw [hits_append, hits_append, hextra, List.append_nil, ← hits_append]
    have htake : s.old.take s.before = s.block.take s.before := by
      unfold Site.old
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    rw [← htake, List.take_append_drop]
  · rw [(onCut s hval).2 (by omega)]

theorem onExact : OnExact := by
  intro s a c r hval hblock hextra hcount
  by_cases hlt : s.before < s.through
  · constructor
    · intro _
      exact hlt
    · intro _
      have hnow : s.now = s.block.take s.before ++ s.extra ++ s.old.drop s.before :=
        (onCut s hval).1 hlt
      have hhits : hits s.now a = [(a, r)] := by
        rw [hnow, hits_append, hits_append, hits_take_eq_nil hblock, hextra]
        have hold : hits s.old a = [] := hits_take_eq_nil hblock
        rw [hits_drop_eq_nil hold]
        simp
      simp [resolve, hhits, lookupColumn, hcount]
  · constructor
    · intro hres
      have hnow : s.now = s.old := (onCut s hval).2 (by omega)
      have hhits : hits s.now a = [] := by
        rw [hnow]
        exact hits_take_eq_nil hblock
      simp [resolve, hhits] at hres
    · intro h
      exact absurd h hlt

end PostSQLFix.FKBranch.OnProofs
