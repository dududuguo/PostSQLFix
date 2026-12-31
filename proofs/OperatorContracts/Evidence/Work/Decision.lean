import Evidence.Decision
set_option autoImplicit false
namespace Evidence.Decision.Proof
open Suite PostSQLFix.Transport

private lemma join_eq_some_iff {α : Type} (o : Option (Option α)) (t : α) :
    o.join = some t ↔ o = some (some t) := by
  cases o with
  | none => simp
  | some y => cases y <;> simp

private lemma all_isSome_iff_complete {A : Type} (xs : List A) (f : Log A) :
    xs.all (fun x => (f x).isSome) = true ↔ Complete xs f := by
  simp [Complete, List.all_eq_true, Option.isSome_iff_ne_none]

theorem image : ∀ {A} (xs : List A) f t, t ∈ hits xs f ↔ Win xs f t := by
  intro A xs f t
  simp [hits, Win, List.mem_eraseDups, List.mem_filterMap, join_eq_some_iff]

private lemma nodup_eraseDups_aux : ∀ (n : Nat) (ts : List Tree), ts.length ≤ n → ts.eraseDups.Nodup
  | 0, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · intro hmem
      have hfilt := List.mem_eraseDups.mp hmem
      simp only [List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at hfilt
      exact hfilt.2 rfl
    · apply nodup_eraseDups_aux n
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)

private lemma hits_nodup {A : Type} (xs : List A) (f : Log A) : (hits xs f).Nodup :=
  nodup_eraseDups_aux _ _ (Nat.le_refl _)

theorem sole : ∀ {A} (xs : List A) f t, decideMenu xs f = .sole t ↔
    Complete xs f ∧ Win xs f t ∧ ∀ u, Win xs f u → u = t := by
  intro A xs f t
  have hnd := hits_nodup xs f
  constructor
  · intro h
    cases hh : hits xs f with
    | nil =>
      simp only [decideMenu, hh] at h
      cases hall : xs.all (fun x => (f x).isSome) <;> simp [hall] at h
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [decideMenu, hh] at h
        cases hall : xs.all (fun x => (f x).isSome)
        · simp [hall] at h
        · simp only [hall, ↓reduceIte, Verdict.sole.injEq] at h
          subst h
          refine ⟨(all_isSome_iff_complete xs f).mp hall, ?_, ?_⟩
          · exact (image xs f a).mp (by rw [hh]; exact List.mem_cons_self)
          · intro u hu
            have hmem : u ∈ hits xs f := (image xs f u).mpr hu
            rw [hh] at hmem
            simpa using hmem
      | cons b bs =>
        simp only [decideMenu, hh] at h
        cases h
  · rintro ⟨hcomp, hwin, huniq⟩
    have hall : xs.all (fun x => (f x).isSome) = true := (all_isSome_iff_complete xs f).mpr hcomp
    unfold decideMenu
    cases hh : hits xs f with
    | nil =>
      have hmem : t ∈ hits xs f := (image xs f t).mpr hwin
      rw [hh] at hmem
      cases hmem
    | cons a rest =>
      cases rest with
      | nil =>
        have ha : Win xs f a := (image xs f a).mp (by rw [hh]; exact List.mem_cons_self)
        have hat : a = t := huniq a ha
        simp [hall, hat]
      | cons b bs =>
        rw [hh] at hnd
        have ha : Win xs f a := (image xs f a).mp (by rw [hh]; exact List.mem_cons_self)
        have hb : Win xs f b := (image xs f b).mp (by rw [hh]; exact List.mem_cons_of_mem a List.mem_cons_self)
        have hab : a = b := (huniq a ha).trans (huniq b hb).symm
        rw [List.nodup_cons] at hnd
        exact absurd (hab ▸ List.mem_cons_self) hnd.1

theorem exhausted : ∀ {A} (xs : List A) f, decideMenu xs f = .exhausted ↔
    ∀ x ∈ xs, f x = some none := by
  intro A xs f
  constructor
  · intro h x hx
    cases hh : hits xs f with
    | nil =>
      simp only [decideMenu, hh] at h
      cases hall : xs.all (fun x => (f x).isSome)
      · simp [hall] at h
      · have hcomp : Complete xs f := (all_isSome_iff_complete xs f).mp hall
        cases hfx : f x with
        | none => exact absurd hfx (hcomp x hx)
        | some y =>
          cases y with
          | none => rfl
          | some u =>
            have hmem : u ∈ hits xs f := (image xs f u).mpr ⟨x, hx, hfx⟩
            rw [hh] at hmem
            cases hmem
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [decideMenu, hh] at h
        cases hall : xs.all (fun x => (f x).isSome) <;> simp [hall] at h
      | cons b bs =>
        simp only [decideMenu, hh] at h
        cases h
  · intro h
    have hcomp : Complete xs f := by
      intro x hx
      rw [h x hx]
      simp
    have hall : xs.all (fun x => (f x).isSome) = true := (all_isSome_iff_complete xs f).mpr hcomp
    have hnil : hits xs f = [] := by
      cases hh : hits xs f with
      | nil => rfl
      | cons a rest =>
        have ha : Win xs f a := (image xs f a).mp (by rw [hh]; exact List.mem_cons_self)
        rcases ha with ⟨x, hx, hfx⟩
        rw [h x hx] at hfx
        cases hfx
    simp [decideMenu, hnil, hall]

theorem conflict : ∀ {A} (xs : List A) f, decideMenu xs f = .conflict ↔
    ∃ t u, Win xs f t ∧ Win xs f u ∧ t ≠ u := by
  intro A xs f
  have hnd := hits_nodup xs f
  constructor
  · intro h
    cases hh : hits xs f with
    | nil =>
      simp only [decideMenu, hh] at h
      cases hall : xs.all (fun x => (f x).isSome) <;> simp [hall] at h
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [decideMenu, hh] at h
        cases hall : xs.all (fun x => (f x).isSome) <;> simp [hall] at h
      | cons b bs =>
        rw [hh] at hnd
        rw [List.nodup_cons] at hnd
        refine ⟨a, b, ?_, ?_, ?_⟩
        · exact (image xs f a).mp (by rw [hh]; exact List.mem_cons_self)
        · exact (image xs f b).mp (by rw [hh]; exact List.mem_cons_of_mem a List.mem_cons_self)
        · intro hab
          exact hnd.1 (hab ▸ List.mem_cons_self)
  · rintro ⟨t, u, ht, hu, hne⟩
    unfold decideMenu
    cases hh : hits xs f with
    | nil =>
      have hmem : t ∈ hits xs f := (image xs f t).mpr ht
      rw [hh] at hmem
      cases hmem
    | cons a rest =>
      cases rest with
      | nil =>
        have hmt : t ∈ hits xs f := (image xs f t).mpr ht
        have hmu : u ∈ hits xs f := (image xs f u).mpr hu
        rw [hh] at hmt hmu
        have hta : t = a := by simpa using hmt
        have hua : u = a := by simpa using hmu
        exact absurd (hta.trans hua.symm) hne
      | cons b bs => rfl

theorem pending : ∀ {A} (xs : List A) f, decideMenu xs f = .pending ↔
    ¬ Complete xs f ∧ ∀ t u, Win xs f t → Win xs f u → t = u := by
  intro A xs f
  have hnd := hits_nodup xs f
  constructor
  · intro h
    cases hh : hits xs f with
    | nil =>
      simp only [decideMenu, hh] at h
      cases hall : xs.all (fun x => (f x).isSome)
      · refine ⟨fun hc => (by rw [(all_isSome_iff_complete xs f).mpr hc] at hall; cases hall), ?_⟩
        intro t _ ht
        have hmt : t ∈ hits xs f := (image xs f t).mpr ht
        rw [hh] at hmt
        cases hmt
      · simp [hall] at h
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [decideMenu, hh] at h
        cases hall : xs.all (fun x => (f x).isSome)
        · refine ⟨fun hc => (by rw [(all_isSome_iff_complete xs f).mpr hc] at hall; cases hall), ?_⟩
          intro t u ht hu
          have hmt : t ∈ hits xs f := (image xs f t).mpr ht
          have hmu : u ∈ hits xs f := (image xs f u).mpr hu
          rw [hh] at hmt hmu
          have hta : t = a := by simpa using hmt
          have hua : u = a := by simpa using hmu
          exact hta.trans hua.symm
        · simp [hall] at h
      | cons b bs =>
        simp only [decideMenu, hh] at h
        cases h
  · rintro ⟨hnc, huniq⟩
    have hna : xs.all (fun x => (f x).isSome) = false := by
      cases hall : xs.all (fun x => (f x).isSome) with
      | false => rfl
      | true => exact absurd ((all_isSome_iff_complete xs f).mp hall) hnc
    unfold decideMenu
    cases hh : hits xs f with
    | nil => simp [hna]
    | cons a rest =>
      cases rest with
      | nil => simp [hna]
      | cons b bs =>
        rw [hh] at hnd
        rw [List.nodup_cons] at hnd
        have ha : Win xs f a := (image xs f a).mp (by rw [hh]; exact List.mem_cons_self)
        have hb : Win xs f b := (image xs f b).mp (by rw [hh]; exact List.mem_cons_of_mem a List.mem_cons_self)
        have hab : a = b := huniq a b ha hb
        exact absurd (hab ▸ List.mem_cons_self) hnd.1

theorem orderFree : ∀ {A} (xs ys : List A) f, (∀ x, x ∈ xs ↔ x ∈ ys) →
    decideMenu xs f = decideMenu ys f := by
  intro A xs ys f hmem
  have hcomp : Complete xs f ↔ Complete ys f := by
    simp [Complete, hmem]
  have hwin : ∀ t, Win xs f t ↔ Win ys f t := by
    intro t
    simp [Win, hmem]
  cases hv : decideMenu xs f with
  | pending =>
    have ⟨hnc, hu⟩ := (pending xs f).mp hv
    symm
    exact (pending ys f).mpr ⟨fun hc => hnc (hcomp.mpr hc),
      fun t u ht hu' => hu t u ((hwin t).mpr ht) ((hwin u).mpr hu')⟩
  | exhausted =>
    have hex := (exhausted xs f).mp hv
    symm
    exact (exhausted ys f).mpr (fun x hx => hex x ((hmem x).mpr hx))
  | conflict =>
    have ⟨t, u, ht, hu, hne⟩ := (conflict xs f).mp hv
    symm
    exact (conflict ys f).mpr ⟨t, u, (hwin t).mp ht, (hwin u).mp hu, hne⟩
  | sole t =>
    have ⟨hc, ht, hu⟩ := (sole xs f t).mp hv
    symm
    exact (sole ys f t).mpr ⟨hcomp.mp hc, (hwin t).mp ht, fun u hu' => hu u ((hwin u).mpr hu')⟩

private lemma win_of_refines {A : Type} {xs : List A} {f g : Log A} {t : Tree}
    (href : Refines xs f g) (hw : Win xs f t) : Win xs g t := by
  rcases hw with ⟨x, hx, hfx⟩
  exact ⟨x, hx, href x hx (some t) hfx⟩

private lemma eq_of_complete_refines {A : Type} {xs : List A} {f g : Log A}
    (hc : Complete xs f) (href : Refines xs f g) : ∀ x ∈ xs, g x = f x := by
  intro x hx
  cases hfx : f x with
  | none => exact absurd hfx (hc x hx)
  | some y => exact href x hx y hfx

theorem stable : ∀ {A} (xs : List A) f g, Refines xs f g → decideMenu xs f ≠ .pending →
    decideMenu xs g = decideMenu xs f := by
  intro A xs f g href hne
  cases hv : decideMenu xs f with
  | pending => exact absurd hv hne
  | conflict =>
    have ⟨t, u, ht, hu, htu⟩ := (conflict xs f).mp hv
    exact (conflict xs g).mpr ⟨t, u, win_of_refines href ht, win_of_refines href hu, htu⟩
  | exhausted =>
    have hex := (exhausted xs f).mp hv
    exact (exhausted xs g).mpr (fun x hx => href x hx none (hex x hx))
  | sole t =>
    have ⟨hc, ht, hu⟩ := (sole xs f t).mp hv
    have heq := eq_of_complete_refines hc href
    refine (sole xs g t).mpr ⟨?_, win_of_refines href ht, ?_⟩
    · intro x hx
      rw [heq x hx]
      exact hc x hx
    · intro u hwu
      rcases hwu with ⟨x, hx, hgx⟩
      rw [heq x hx] at hgx
      exact hu u ⟨x, hx, hgx⟩

theorem earlyStop : ∀ {A} (xs ys : List A) f g, xs ⊆ ys → Refines xs f g →
    decideMenu xs f = .conflict → decideMenu ys g = .conflict := by
  intro A xs ys f g hsub href hconf
  have ⟨t, u, ht, hu, hne⟩ := (conflict xs f).mp hconf
  have hlift : ∀ w, Win xs f w → Win ys g w := by
    intro w ⟨x, hx, hfx⟩
    exact ⟨x, hsub hx, href x hx (some w) hfx⟩
  exact (conflict ys g).mpr ⟨t, u, hlift t ht, hlift u hu, hne⟩

theorem uncertainty : ∀ {A} (xs : List A) f, decideMenu xs f = .pending →
    ∃ g h, Refines xs f g ∧ Refines xs f h ∧ Complete xs g ∧ Complete xs h ∧
      decideMenu xs g ≠ decideMenu xs h := by
  intro A xs f hp
  have ⟨hnc, huniq⟩ := (pending xs f).mp hp
  have hex0 : ∃ x₀ ∈ xs, f x₀ = none := by
    by_contra h
    push Not at h
    exact hnc h
  rcases hex0 with ⟨x₀, hx₀, hfx₀⟩
  let g : Log A := fun x => match f x with | some y => some y | none => some none
  have hrg : Refines xs f g := by
    intro x _ y hfx
    simp [g, hfx]
  have hcg : Complete xs g := by
    intro x _
    cases hfx : f x <;> simp [g, hfx]
  have hwg : ∀ t, Win xs g t ↔ Win xs f t := by
    intro t
    constructor
    · rintro ⟨x, hx, hgx⟩
      cases hfx : f x with
      | none => simp [g, hfx] at hgx
      | some y =>
        simp [g, hfx] at hgx
        exact ⟨x, hx, by rw [hfx, hgx]⟩
    · exact win_of_refines hrg
  by_cases hwin : ∃ t, Win xs f t
  · rcases hwin with ⟨t, ht⟩
    let t₁ : Tree := Tree.pair t t
    have hne : t ≠ t₁ := by
      intro heq
      have hh := congrArg height heq
      simp [t₁, height] at hh
    let h : Log A := fun x => match f x with | some y => some y | none => some (some t₁)
    have hrh : Refines xs f h := by
      intro x _ y hfx
      simp [h, hfx]
    have hch : Complete xs h := by
      intro x _
      cases hfx : f x <;> simp [h, hfx]
    have hdg : decideMenu xs g = .sole t := by
      refine (sole xs g t).mpr ⟨hcg, (hwg t).mpr ht, ?_⟩
      intro u hu
      exact huniq u t ((hwg u).mp hu) ht
    have hdh : decideMenu xs h = .conflict := by
      refine (conflict xs h).mpr ⟨t, t₁, win_of_refines hrh ht, ?_, hne⟩
      exact ⟨x₀, hx₀, by simp [h, hfx₀]⟩
    exact ⟨g, h, hrg, hrh, hcg, hch, by rw [hdg, hdh]; simp⟩
  · let t₁ : Tree := Tree.tip ⟨"", []⟩
    let h : Log A := fun x => match f x with | some y => some y | none => some (some t₁)
    have hrh : Refines xs f h := by
      intro x _ y hfx
      simp [h, hfx]
    have hch : Complete xs h := by
      intro x _
      cases hfx : f x <;> simp [h, hfx]
    have hdg : decideMenu xs g = .exhausted := by
      refine (exhausted xs g).mpr ?_
      intro x hx
      cases hfx : f x with
      | none => simp [g, hfx]
      | some y =>
        cases y with
        | none => simp [g, hfx]
        | some u => exact absurd ⟨u, x, hx, hfx⟩ hwin
    have hdh : decideMenu xs h = .sole t₁ := by
      refine (sole xs h t₁).mpr ⟨hch, ⟨x₀, hx₀, by simp [h, hfx₀]⟩, ?_⟩
      rintro u ⟨x, hx, hhx⟩
      cases hfx : f x with
      | none =>
        simp [h, hfx] at hhx
        exact hhx.symm
      | some y =>
        cases y with
        | none => simp [h, hfx] at hhx
        | some w => exact absurd ⟨w, x, hx, hfx⟩ hwin
    exact ⟨g, h, hrg, hrh, hcg, hch, by rw [hdg, hdh]; simp⟩

private lemma evaluate_eq_some (b : Auth.Book) (E : Environment) (id : Nat) (s : Session)
    (a : Attempt) (v : Option Tree) (h : evaluate b E id s a = some v) :
    (∃ r, a.receipt = some r ∧ r.result ≠ .timeout ∧ r.snapshot = E.snapshot ∧
      r.executor = E.executor ∧ r.origin = s.initial ∧ r.sql = a.sql) ∧
    (∃ ev, E.compile s.current a.sql = some ev ∧
      ∀ j ∈ Auth.jobs ev, loaded b E id s j = true) ∧
    v = (run b E id s a).map Session.current := by
  unfold evaluate at h
  cases hr : a.receipt with
  | none => simp [hr] at h
  | some r =>
    simp [hr, guard] at h
    split at h
    · rename_i hguard
      rcases hguard with ⟨⟨⟨⟨hto, hsnap⟩, hexec⟩, horig⟩, hsql⟩
      cases ha1 : E.analyze s.current with
      | none => simp [ha1] at h
      | some _ =>
        cases ha2 : E.analyze a.sql with
        | none => simp [ha1, ha2] at h
        | some _ =>
          cases hc : E.compile s.current a.sql with
          | none => simp [ha1, ha2, hc] at h
          | some ev =>
            simp [ha1, ha2, hc] at h
            split at h
            · rename_i hjobs
              simp at h
              refine ⟨⟨r, rfl, hto, hsnap, hexec, horig, hsql⟩, ⟨ev, rfl, ?_⟩, h.symm⟩
              exact List.all_eq_true.mp hjobs
            · simp at h
    · simp at h

private lemma observe_ne_none (b : Auth.Book) (E : Environment) (id : Nat) (s : Session)
    (seen : Attempt → Bool) (a : Attempt) (h : observe b E id s seen a ≠ none) :
    seen a = true ∧ ∃ v, evaluate b E id s a = some v := by
  unfold observe at h
  cases hs : seen a with
  | false => simp [hs] at h
  | true =>
    simp [hs] at h
    exact ⟨rfl, Option.ne_none_iff_exists'.mp h⟩

private lemma run_eq_some_accept (b : Auth.Book) (E : Environment) (id : Nat) (s : Session)
    (a : Attempt) (u : Session) (h : run b E id s a = some u) :
    ∃ qs : List (Bag.Test Nat Nat), ∃ bs,
      accept (constrain E qs) s (proposed s a.sql a.channel bs) a.receipt = some u := by
  unfold run Auth.gate at h
  cases hcol : Auth.collect b E id s a.sql with
  | none => simp [hcol] at h
  | some qs =>
    simp [hcol] at h
    unfold admitRoute at h
    split at h
    · have ⟨bs, _, hacc⟩ := Suite.Lab.Search.noHiddenChoice
        (constrain E qs) s a.sql a.channel a.receipt u h
      exact ⟨qs, bs, hacc⟩
    · cases h

theorem timeout : ∀ b E id s seen xs (a : Attempt) r, a ∈ xs → a.receipt = some r →
    r.result = .timeout → ∀ t, decideMenu xs (observe b E id s seen) ≠ .sole t := by
  intro b E id s seen xs a r hmem hrec hto t hsole
  have ⟨hcomp, _, _⟩ := (sole xs (observe b E id s seen) t).mp hsole
  have ⟨_, v, hev⟩ := observe_ne_none b E id s seen a (hcomp a hmem)
  have ⟨⟨r', hr', hne, _⟩, _, _⟩ := evaluate_eq_some b E id s a v hev
  rw [hrec] at hr'
  cases hr'
  exact hne hto

theorem truncated : ∀ b E id s seen xs t, decideMenu xs (observe b E id s seen) = .sole t →
    ∀ a ∈ xs, seen a = true := by
  intro b E id s seen xs t hsole a hmem
  have ⟨hcomp, _, _⟩ := (sole xs (observe b E id s seen) t).mp hsole
  exact (observe_ne_none b E id s seen a (hcomp a hmem)).1

theorem evidenceNeeded : ∀ b E id s seen xs t, decideMenu xs (observe b E id s seen) = .sole t →
    ∀ a ∈ xs, ∃ ev, E.compile s.current a.sql = some ev ∧
      ∀ j ∈ Auth.jobs ev, loaded b E id s j = true := by
  intro b E id s seen xs t hsole a hmem
  have ⟨hcomp, _, _⟩ := (sole xs (observe b E id s seen) t).mp hsole
  have ⟨_, v, hev⟩ := observe_ne_none b E id s seen a (hcomp a hmem)
  exact (evaluate_eq_some b E id s a v hev).2.1

theorem freshness : ∀ b E id s seen xs, Complete xs (observe b E id s seen) →
    ∀ a ∈ xs, ∃ r, a.receipt = some r ∧ r.snapshot = E.snapshot ∧ r.executor = E.executor ∧
      r.origin = s.initial ∧ r.sql = a.sql ∧ r.result ≠ .timeout := by
  intro b E id s seen xs hcomp a hmem
  have ⟨_, v, hev⟩ := observe_ne_none b E id s seen a (hcomp a hmem)
  have ⟨⟨r, hr, hto, hsnap, hexec, horig, hsql⟩, _, _⟩ := evaluate_eq_some b E id s a v hev
  exact ⟨r, hr, hsnap, hexec, horig, hsql, hto⟩

theorem final : ∀ b E id (s : Session) seen xs t, (active s.ledger).card = 1 →
    decideMenu xs (observe b E id s seen) = .sole t →
    ∃ a ∈ xs, ∃ u, run b E id s a = some u ∧ u.current = t ∧ active u.ledger = ∅ ∧
      output E u = t ∧ ∃ r, a.receipt = some r ∧ r.sql = t ∧ r.origin = s.initial ∧
        r.snapshot = E.snapshot ∧ r.executor = E.executor ∧ (r.result = .rows ∨ r.result = .empty) := by
  intro b E id s seen xs t hcard hsole
  have ⟨_, hwin, _⟩ := (sole xs (observe b E id s seen) t).mp hsole
  rcases hwin with ⟨a, hmem, hobs⟩
  have hev : evaluate b E id s a = some (some t) := by
    unfold observe at hobs
    split at hobs
    · exact hobs
    · cases hobs
  have ⟨_, _, hmap⟩ := evaluate_eq_some b E id s a (some t) hev
  rcases Option.map_eq_some_iff.mp hmap.symm with ⟨u, hrun, hcur⟩
  rcases run_eq_some_accept b E id s a u hrun with ⟨qs, bs, hacc⟩
  have hdec := Suite.Lab.Integration.decrease (constrain E qs) s
    (proposed s a.sql a.channel bs) a.receipt u hacc
  rw [hcard] at hdec
  have hempty : active u.ledger = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hdec)
  have ⟨_, _, hucur⟩ := Suite.Lab.Integration.sourceIdentity (constrain E qs) s
    (proposed s a.sql a.channel bs) a.receipt u hacc
  have hsql : a.sql = t := hucur.symm.trans hcur
  have ⟨r, hrec, _, horig, hrsql, hexec, hsnap, hres, hout⟩ :=
    Suite.Lab.Integration.receipt (constrain E qs) s
      (proposed s a.sql a.channel bs) a.receipt u hacc hempty
  have houtE : output E u = t := by
    have : output (constrain E qs) u = output E u := by
      simp [output, usable, constrain]
    rw [← this, hout]
    exact hsql
  refine ⟨a, hmem, u, hrun, hcur, hempty, houtE, r, hrec, ?_, horig, hsnap, hexec, hres⟩
  exact hrsql.trans hsql

theorem noSilentChange : ∀ b E id s seen xs t, decideMenu xs (observe b E id s seen) = .sole t →
    t ≠ s.current := by
  intro b E id s seen xs t hsole
  have ⟨_, hwin, _⟩ := (sole xs (observe b E id s seen) t).mp hsole
  rcases hwin with ⟨a, _, hobs⟩
  have hev : evaluate b E id s a = some (some t) := by
    unfold observe at hobs
    split at hobs
    · exact hobs
    · cases hobs
  have ⟨_, _, hmap⟩ := evaluate_eq_some b E id s a (some t) hev
  rcases Option.map_eq_some_iff.mp hmap.symm with ⟨u, hrun, hcur⟩
  rcases run_eq_some_accept b E id s a u hrun with ⟨qs, bs, hacc⟩
  have hns := Suite.Lab.Integration.noStutter (constrain E qs) s
    (proposed s a.sql a.channel bs) a.receipt u hacc
  rw [hcur] at hns
  exact hns

theorem duplicateWins : ∃ f : Log Bool, ∃ t, f true = some (some t) ∧ f false = some (some t) ∧
    decideMenu [true,false] f = .sole t := by
  let t : Tree := Tree.tip ⟨"", []⟩
  refine ⟨fun _ => some (some t), t, rfl, rfl, ?_⟩
  refine (sole [true, false] (fun _ => some (some t)) t).mpr ⟨?_, ?_, ?_⟩
  · intro x _
    simp
  · exact ⟨true, by simp, rfl⟩
  · rintro u ⟨_, _, hu⟩
    cases hu
    rfl

theorem targets : Goals :=
  ⟨image, sole, exhausted, conflict, pending, orderFree, stable, earlyStop,
   uncertainty, timeout, truncated, evidenceNeeded, freshness, final,
   noSilentChange, duplicateWins⟩

end Evidence.Decision.Proof
