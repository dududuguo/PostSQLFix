import Adapter

namespace AdapterWork.Scope
open Adapter Adapter.Scope

theorem prefer_some (o : Option Path) (p : Path) : ∃ q, prefer o p = some q := by
  cases o with
  | none => exact ⟨p, rfl⟩
  | some q =>
    unfold prefer
    by_cases h : p.length ≥ q.length
    · exact ⟨p, by simp [h]⟩
    · exact ⟨q, by simp [h]⟩

theorem fold_some : ∀ (xs : List Path) (q : Path), ∃ r, xs.foldl prefer (some q) = some r
  | [], q => ⟨q, rfl⟩
  | x :: xs, q => by
    obtain ⟨q', hq⟩ := prefer_some (some q) x
    simp only [List.foldl_cons, hq]
    exact fold_some xs q'

theorem fold_mem : ∀ (xs : List Path) (o : Option Path) (p : Path),
    xs.foldl prefer o = some p → p ∈ xs ∨ o = some p
  | [], o, p, h => Or.inr h
  | x :: xs, o, p, h => by
    simp only [List.foldl_cons] at h
    rcases fold_mem xs _ p h with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · cases o with
      | none =>
        simp [prefer] at h1
        exact Or.inl (by simp [h1])
      | some q =>
        unfold prefer at h1
        by_cases hl : x.length ≥ q.length
        · simp [hl] at h1
          exact Or.inl (by simp [h1])
        · simp [hl] at h1
          exact Or.inr (by simp [h1])

theorem fold_max : ∀ (xs : List Path) (o : Option Path) (p : Path),
    xs.foldl prefer o = some p →
      (∀ q ∈ xs, q.length ≤ p.length) ∧ (∀ q, o = some q → q.length ≤ p.length)
  | [], o, p, h => by
    simp only [List.foldl_nil] at h
    refine ⟨by simp, ?_⟩
    intro q hq
    rw [h] at hq
    cases hq
    exact Nat.le_refl _
  | x :: xs, o, p, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := fold_max xs _ p h
    cases o with
    | none =>
      have hx := h2 x (by simp [prefer])
      refine ⟨?_, by simp⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hx
      · exact h1 q hq
    | some r =>
      unfold prefer at h2
      by_cases hl : x.length ≥ r.length
      · have hx := h2 x (by simp [hl])
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact hx
          · exact h1 q hq
        · intro q hq
          cases hq
          exact Nat.le_trans hl hx
      · have hr := h2 r (by simp [hl])
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge hl)) hr
          · exact h1 q hq
        · intro q hq
          cases hq
          exact hr

theorem chain_explicit : ∀ (xs : List Name) (js : List Edge), (∀ j ∈ js, j.comma = false) →
    chain xs js = xs ++ js.map Edge.alias
  | xs, [], _ => by simp [chain]
  | xs, j :: js, h => by
    have hj : j.comma = false := h j (by simp)
    have ih := chain_explicit (xs ++ [j.alias]) js (fun k hk => h k (by simp [hk]))
    simp only [chain, List.foldl_cons] at ih ⊢
    rw [show extend xs j = xs ++ [j.alias] by simp [extend, hj], ih]
    simp

theorem collect_barrier : ∀ (xs : List (Frame × Bool)) (f : Frame) (ys : List (Frame × Bool)),
    collect (xs ++ [(f,false)] ++ ys) = collect (xs ++ [(f,false)])
  | [], f, ys => by simp [collect]
  | (g, b) :: xs, f, ys => by
    cases b with
    | false => simp [collect]
    | true =>
      simp only [List.cons_append, collect, ite_true]
      exact congrArg _ (collect_barrier xs f ys)

theorem collect_open : ∀ (xs : List Frame), collect (xs.map fun f => (f,true)) = xs
  | [] => rfl
  | x :: xs => by simp [collect, collect_open xs]

theorem collect_prefix : ∀ (xs : List (Frame × Bool)), (collect xs).IsPrefix (xs.map Prod.fst)
  | [] => List.nil_prefix
  | (f, b) :: xs => by
    cases b with
    | false => simp [collect]
    | true =>
      simp only [collect, ite_true, List.map_cons]
      exact (List.prefix_cons_inj f).2 (collect_prefix xs)

theorem targets : Adapter.Scope.Targets where
  pathRoundtrip := by intro xs; simp [path]
  pathInjective := by intro xs ys h; simpa [path] using h
  pathChild := by intro x xs; simp [path]
  directoryExact := by
    intro xs ys
    unfold directory
    by_cases h : (xs.map Prod.fst).Nodup
    · simp only [h, ite_true, Option.some.injEq, true_and]
      exact ⟨fun e => e.symm, fun e => e.symm⟩
    · simp [h]
  directoryReject := by
    intro xs
    unfold directory
    by_cases h : (xs.map Prod.fst).Nodup <;> simp [h]
  duplicate := by
    intro a s t l m r
    unfold directory
    have : ¬ ((l ++ [(a,s)] ++ m ++ [(a,t)] ++ r).map Prod.fst).Nodup := by
      intro hn
      simp only [List.map_append, List.map_cons, List.append_assoc,
        List.cons_append, List.nil_append] at hn
      have h2 := (List.nodup_append.1 hn).2.1
      have h3 := (List.nodup_cons.1 h2).1
      exact h3 (by simp)
    rw [if_neg this]
  actualProducer := by
    intro xs p h
    rcases fold_mem xs none p h with h1 | h1
    · exact h1
    · cases h1
  deepest := by
    intro xs p q h hq
    exact (fold_max xs none p h).1 q hq
  lastTie := by
    intro xs p h
    unfold cte
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    cases hc : xs.foldl prefer none with
    | none => rfl
    | some q =>
      have hq : q ∈ xs := by
        rcases fold_mem xs none q hc with h1 | h1
        · exact h1
        · cases h1
      simp [prefer, h q hq]
  noProducer := by
    intro xs
    cases xs with
    | nil => simp [cte]
    | cons x xs =>
      simp only [cte, List.foldl_cons, reduceCtorEq, iff_false]
      obtain ⟨r, hr⟩ := fold_some xs x
      simp [prefer, hr]
  qualified := by intro src xs; simp [resolve]
  resolveCte := by intro src xs p h; simp [resolve, h]
  segment := by intro xs js ks; simp [chain, List.foldl_append]
  commaReset := by
    intro xs js a ks
    simp [chain, List.foldl_append, extend]
  explicit := chain_explicit
  lastVisible := by
    intro xs js j
    simp only [chain, List.foldl_append, List.foldl_cons, List.foldl_nil, extend]
    split <;> simp
  commonSplit := by
    intro a xs ys
    simp only [common, List.mem_append]
    exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  noCapture := by
    intro a xs ys h h2
    exact h (fun x hx => h2 x (List.mem_append_left _ hx))
  prefixExact := by intro a xs ys; simp [restrictTo]
  slotsExact := by intro f e; simp [slots]
  barrier := collect_barrier
  openChain := collect_open
  order := collect_prefix
  distinctOrders := ⟨[], ⟨true, "a"⟩, by simp [restrictTo, chain, extend], rfl⟩

end AdapterWork.Scope
