import Contracts
import Proofs.Gate

/-! Proofs of `PostSQLFix.Contracts.Lift.Targets`: a lift retires only the nesting key. -/
set_option autoImplicit false
namespace PostSQLFix.Contracts.Lift.Proofs
open PostSQLFix PostSQLFix.Proofs PostSQLFix.Contracts.Lift

theorem exactContract : ExactContract := by
  intro q t
  rcases t with ⟨cte, src, gk, ia, arg, ex, fr, us, oa, out⟩
  simp only [check, fresh, construct, Legal, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq, Lifted.mk.injEq, true_and]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h9.symm, h10.symm, h5.symm, h6.symm, h7.symm, h8.symm,
      h11.symm, h12.symm⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h7.symm, h8.symm, h9.symm, h10.symm, h5.symm, h6.symm,
      h11.symm, h12.symm⟩

theorem roleSeparation : RoleSeparation := by
  intro s name h
  have := congrArg Fault.role h
  simp [origin] at this

theorem nesting_not_mem_bindings (db : Catalog) (s : Support) (g x : Col) :
    Key.nesting ∉ bindings db s g x := by
  simp [bindings]

theorem after_of_legal {db : Catalog} {q : Nested} {t : Lifted} (h : Legal q t) :
    after db t = bindings db q.src q.groupKey q.arg := by
  obtain ⟨-, -, -, -, hfr, hus, hsrc, hg, -, harg, -, -⟩ := h
  simp [after, hfr, hus, hsrc, hg, harg]

theorem transport_legal {db : Catalog} {q : Nested} {t : Lifted} (h : Legal q t) :
    after db t = (before db q).erase .nesting ∧
    (after db t).card + 1 = (before db q).card ∧
    ∀ f, Key.binding f ∈ after db t ↔ Key.binding f ∈ before db q := by
  have hn := nesting_not_mem_bindings db q.src q.groupKey q.arg
  rw [after_of_legal h]
  refine ⟨?_, ?_, ?_⟩
  · simp only [before]
    rw [Finset.erase_insert hn]
  · simp only [before]
    rw [Finset.card_insert_of_notMem hn]
  · intro f
    simp [before]

theorem transport : Transport := by
  intro db q t hc
  exact transport_legal ((exactContract q t).1 hc)

theorem exactCommit : ExactCommit := by
  intro db q t h hd hl
  obtain ⟨hafter, hcard, -⟩ := transport_legal (db := db) hl
  have hcheck : check q t = true := (exactContract q t).2 hl
  have hge : ¬ ((after db t).card ≥ (before db q).card) := by omega
  have hsub : after db t ⊆ before db q := by rw [hafter]; exact Finset.erase_subset _ _
  have hinter : (after db t ∩ h).card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
    exact Disjoint.mono_left hsub hd
  have hH : h ∪ (before db q \ after db t) = insert .nesting h := by
    have hmem : Key.nesting ∈ before db q := Finset.mem_insert_self _ _
    rw [hafter, show before db q \ (before db q).erase .nesting = {Key.nesting} by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hk1, hk2⟩; by_contra hne; exact hk2 ⟨hne, hk1⟩
      · rintro rfl; exact ⟨hmem, fun h => h.1 rfl⟩]
    rw [Finset.union_comm, ← Finset.insert_eq]
  have hplan : ([{()}] : List (Finset Unit)).find? (fun L => decide (0 < L.card) &&
      decide (L ⊆ (env db).candidateOps (.nested q)) && (env db).planCheck (.nested q) (.lifted t) L)
      = some {()} := by
    simp [env, hcheck]
  simp only [gate, env] at hplan ⊢
  simp only [hge, if_false, hinter, ne_eq, not_true_eq_false, hplan, hH]

theorem gateIff : GateIff := by
  intro db q t h hd
  constructor
  · rintro ⟨L, next, hg⟩
    obtain ⟨tq, h', w, hr, -, -, -, -, hpass, -⟩ := gate_eq_accept (env db) hg
    simp only [Reply.candidate.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact (exactContract q t).1 hpass.2.2
  · intro hl
    exact ⟨_, _, exactCommit db q t h hd hl⟩

theorem examples : Examples := by
  have hlegal : Legal sample good := (exactContract sample good).1 (by decide)
  have hbefore : before catalog sample = {Key.nesting, missing} := by decide
  have hafter : after catalog good = {missing} := by decide
  refine ⟨hbefore, hafter, ?_, by decide, by decide, by decide, by decide⟩
  have := exactCommit catalog sample good ∅ (Finset.disjoint_empty_right _) hlegal
  rw [this, hafter]
  rfl

theorem targets : Targets :=
  ⟨exactContract, roleSeparation, transport, gateIff, exactCommit, examples⟩

end PostSQLFix.Contracts.Lift.Proofs
