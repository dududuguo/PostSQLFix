import FKBranchTargets
set_option autoImplicit false
namespace PostSQLFix.FKBranch.BatchProofs
open PostSQLFix PostSQLFix.FKBranch PostSQLFix.ScopeCTE.Scope

private lemma batch_cons (q : Query) (u : Ticket) (rest : List Ticket) :
    batch q (u :: rest) = batch (install q u) rest := rfl

private lemma batch_other (q : Query) (ts : List Ticket) (n : Nat)
    (h : ∀ t ∈ ts, t.address ≠ n) : batch q ts n = q n := by
  induction ts generalizing q with
  | nil => rfl
  | cons u rest ih =>
    rw [batch_cons]
    rw [ih (install q u) (fun t ht => h t (List.mem_cons_of_mem u ht))]
    have hu : n ≠ u.address := (h u List.mem_cons_self).symm
    simp [install, hu]

private lemma batch_mem (q : Query) (ts : List Ticket) (t : Ticket)
    (hnd : (ts.map Ticket.address).Nodup) (ht : t ∈ ts) :
    batch q ts t.address = rewrite (q t.address) t := by
  induction ts generalizing q with
  | nil => cases ht
  | cons u rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hu_not_mem, hnd_rest⟩
    rw [batch_cons]
    rcases List.mem_cons.mp ht with rfl | ht_rest
    · have hother : ∀ v ∈ rest, v.address ≠ t.address := by
        intro v hv hEq
        exact hu_not_mem (List.mem_map.mpr ⟨v, hv, hEq⟩)
      rw [batch_other (install q t) rest t.address hother]
      simp [install]
    · have hne : t.address ≠ u.address := by
        intro hEq
        exact hu_not_mem (List.mem_map.mpr ⟨t, ht_rest, hEq⟩)
      rw [ih (install q u) hnd_rest ht_rest]
      simp [install, hne]

theorem independent : Independent := by
  intro q t u hne
  funext n
  unfold install
  by_cases h1 : n = u.address
  · subst h1
    have h2 : u.address ≠ t.address := hne.symm
    simp [h2]
  · by_cases h2 : n = t.address
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem confluence : Confluence := by
  intro catalog q ts us hleg hperm
  rcases hleg with ⟨hne, hnd, hgrant⟩
  have hnd_us : (us.map Ticket.address).Nodup :=
    (hperm.map Ticket.address).nodup_iff.mp hnd
  refine ⟨⟨?_, hnd_us, fun t ht => hgrant t (hperm.mem_iff.mpr ht)⟩, ?_⟩
  · intro hus
    have hlen := hperm.length_eq
    rw [hus] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen)
  · funext n
    by_cases h : ∃ t ∈ ts, t.address = n
    · rcases h with ⟨t, ht, rfl⟩
      rw [batch_mem q ts t hnd ht, batch_mem q us t hnd_us (hperm.mem_iff.mp ht)]
    · have h1 : ∀ t ∈ ts, t.address ≠ n := fun t ht hEq => h ⟨t, ht, hEq⟩
      have h2 : ∀ t ∈ us, t.address ≠ n := fun t ht hEq => h ⟨t, hperm.mem_iff.mpr ht, hEq⟩
      rw [batch_other q ts n h1, batch_other q us n h2]

theorem frame : Frame := by
  intro catalog q ts hleg
  rcases hleg with ⟨_, hnd, hgrant⟩
  constructor
  · constructor
    · intro t ht
      have ht' : t ∈ ts := List.mem_toFinset.mp ht
      have hb : batch q ts t.address = rewrite (q t.address) t :=
        batch_mem q ts t hnd ht'
      refine ⟨hgrant t ht', ⟨hb, ?_⟩, ?_⟩
      · rw [hb]
        rfl
      · intro p v ⟨hp, hv⟩
        subst hp
        subst hv
        exact ⟨rfl, hb⟩
    · intro n hnw
      have hother : ∀ t ∈ ts, t.address ≠ n := fun t ht hEq =>
        hnw ⟨t, List.mem_toFinset.mpr ht, rewrite (q t.address) t, hEq.symm, rfl⟩
      exact batch_other q ts n hother
  · intro n
    by_cases h : ∃ t ∈ ts, t.address = n
    · rcases h with ⟨t, ht, rfl⟩
      rw [batch_mem q ts t hnd ht]
      rfl
    · have hother : ∀ t ∈ ts, t.address ≠ n := fun t ht hEq => h ⟨t, ht, hEq⟩
      rw [batch_other q ts n hother]

theorem exactCandidate : ExactCandidate := by
  intro catalog q ts u hleg
  constructor
  · intro hsp
    rcases hleg with ⟨_, hnd, _⟩
    funext n
    by_cases h : ∃ t ∈ ts, t.address = n
    · rcases h with ⟨t, ht, rfl⟩
      have hpost : u t.address = rewrite (q t.address) t :=
        (hsp.1 t (List.mem_toFinset.mpr ht)).2.1.1
      rw [hpost, batch_mem q ts t hnd ht]
    · have hother : ∀ t ∈ ts, t.address ≠ n := fun t ht hEq => h ⟨t, ht, hEq⟩
      have hnw : ¬ Written (blocks catalog) q ts.toFinset n := by
        rintro ⟨t, ht, v, hp, _⟩
        exact hother t (List.mem_toFinset.mp ht) hp.symm
      have hu : u n = q n := hsp.2 n hnw
      rw [hu, batch_other q ts n hother]
  · intro hu
    subst hu
    exact (frame catalog q ts hleg).1

theorem prefixGrant : PrefixGrant := by
  intro catalog q xs t ys hleg
  rcases hleg with ⟨_, hnd, hgrant⟩
  rw [List.map_append, List.map_cons, List.nodup_append] at hnd
  have hother : ∀ u ∈ xs, u.address ≠ t.address := fun u hu =>
    hnd.2.2 u.address (List.mem_map.mpr ⟨u, hu, rfl⟩) t.address List.mem_cons_self
  have heq : batch q xs t.address = q t.address :=
    batch_other q xs t.address hother
  have ht_grant : UserGrant catalog q t :=
    hgrant t (List.mem_append.mpr (Or.inr List.mem_cons_self))
  refine ⟨?_, heq⟩
  unfold UserGrant at ht_grant ⊢
  dsimp only at ht_grant ⊢
  rw [heq]
  exact ht_grant

end PostSQLFix.FKBranch.BatchProofs
