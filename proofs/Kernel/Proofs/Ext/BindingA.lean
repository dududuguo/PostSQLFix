import PostSQLFix
import Binding
import Proofs.Gate
import Proofs.Run
import Proofs.Safety
import Extensions.Monitor
import Proofs.ReplayProof
import Proofs.K2aProof
import Proofs.Binding.Detect
import Proofs.Binding.Repair
import Proofs.Binding.Example
import Proofs.Binding.Acceptance
import Extensions.Binding
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Extensions.Binding.Proofs
open PostSQLFix PostSQLFix.Proofs PostSQLFix.Binding PostSQLFix.Binding.Proofs PostSQLFix.Extensions PostSQLFix.Extensions.Binding

theorem atSite_applyEdit (q : Query) (e : Edit) (i : Site) :
    atSite (applyEdit q e) i = rebind e (atSite q i) := by
  cases i <;> rfl

theorem accept_inv {s : State Query Key} {r : Reply Query Bool} {L : Finset Edit}
    {t : State Query Key} (hg : gate environment s r = .accept L t) :
    ∃ e h, e ∈ choices s.q ∧ L = {e} ∧ r = .candidate (applyEdit s.q e) h ∧
      t = ⟨applyEdit s.q e, violations (applyEdit s.q e),
        s.H ∪ (s.V \ violations (applyEdit s.q e))⟩ := by
  obtain ⟨tq, h, w, hr, ha, -, -, -, hpass, ht⟩ := gate_eq_accept environment hg
  simp only [environment, Option.some.injEq] at ha
  subst ha
  have hcheck := hpass.2.2
  simp only [environment, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨e, he, hL, hq⟩
  subst hL
  subst hq
  exact ⟨e, h, he, rfl, hr, ht⟩

private def SiteRel (q q' : Query) : Prop :=
  q'.threshold = q.threshold ∧
  (∀ i, (atSite q' i).column = (atSite q i).column) ∧
  (∀ i, Bound (atSite q i) → atSite q' i = atSite q i) ∧
  (∀ i j, atSite q i = atSite q j → atSite q' i = atSite q' j)

private lemma siteRel_applyEdit {q q' : Query} {e : Edit}
    (hrel : SiteRel q q') (he : e ∈ choices q') :
    SiteRel q (applyEdit q' e) := by
  have happ : Applicable q' e := (candidates q' e).mp he
  obtain ⟨hthr, hcol, hbound, heq⟩ := hrel
  refine ⟨hthr, ?_, ?_, ?_⟩
  · intro i
    rw [atSite_applyEdit, rebind]
    split_ifs with hsrc
    · simp only [target, ← hsrc]
      exact hcol i
    · exact hcol i
  · intro i hb
    have hi : atSite q' i = atSite q i := hbound i hb
    have hne : atSite q' i ≠ e.source := by
      intro hsrc
      apply happ.2.1
      rw [← hsrc, hi]
      exact hb
    rw [atSite_applyEdit, rebind, if_neg hne, hi]
  · intro i j hij
    rw [atSite_applyEdit, atSite_applyEdit, heq i j hij]

private lemma stableSites_aux {K : Nat} {q : Query} {c d : Cursor Query Key}
    {es : List (Event Query Key Edit Bool)}
    (hex : Execution environment K c es d) (hrel : SiteRel q c.state.q) :
    SiteRel q d.state.q := by
  induction hex with
  | nil c => exact hrel
  | cons hen hadv rest ih =>
    rename_i c0 d0 f0 e0 es0
    have hd : d0 = recordedNext c0 ⟨e0.reply, gate environment c0.state e0.reply⟩ :=
      (Prod.mk.inj hadv).2.symm
    subst hd
    cases hg : gate environment c0.state e0.reply with
    | reject why =>
      simp only [recordedNext, hg] at ih
      exact ih hrel
    | accept L t =>
      obtain ⟨ed, h, hed, -, -, rfl⟩ := accept_inv hg
      simp only [recordedNext, hg] at ih
      exact ih (siteRel_applyEdit hrel hed)

theorem stableSites : StableSites := by
  intro K q es c hex
  exact stableSites_aux hex ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

private lemma exactProgress_aux {K : Nat} {V0 : Finset Key} {c d : Cursor Query Key}
    {es : List (Event Query Key Edit Bool)}
    (hex : Execution environment K c es d)
    (hV : c.state.V = violations c.state.q)
    (hsub : c.state.V ⊆ V0)
    (hH : c.state.H = V0 \ c.state.V) :
    d.state.V ⊆ V0 ∧ d.state.H = V0 \ d.state.V ∧
      countAccept es + d.state.V.card = c.state.V.card := by
  induction hex with
  | nil c =>
    exact ⟨hsub, hH, by simp [countAccept]⟩
  | cons hen hadv rest ih =>
    rename_i c0 d0 f0 e0 es0
    have hd : d0 = recordedNext c0 ⟨e0.reply, gate environment c0.state e0.reply⟩ :=
      (Prod.mk.inj hadv).2.symm
    have hedec : e0.decision = gate environment c0.state e0.reply :=
      (congrArg Event.decision (Prod.mk.inj hadv).1).symm
    subst hd
    rw [countAccept_cons, hedec]
    cases hg : gate environment c0.state e0.reply with
    | reject why =>
      simp only [recordedNext, hg] at ih ⊢
      simpa using ih hV hsub hH
    | accept L t =>
      obtain ⟨ed, h, hed, -, -, rfl⟩ := accept_inv hg
      have happ : Applicable c0.state.q ed := (candidates c0.state.q ed).mp hed
      have hviol : violations (applyEdit c0.state.q ed) =
          (violations c0.state.q).erase (Key.unbound ed.source) :=
        (r2 c0.state.q ed happ).2
      have hmem : Key.unbound ed.source ∈ c0.state.V := by
        rw [hV]
        exact (detection c0.state.q ed.source).mpr ⟨happ.1, happ.2.1⟩
      have hdV : violations (applyEdit c0.state.q ed) = c0.state.V.erase (Key.unbound ed.source) := by
        rw [hviol, hV]
      have hdsub_c : violations (applyEdit c0.state.q ed) ⊆ c0.state.V := by
        rw [hdV]
        exact Finset.erase_subset _ _
      have hdsub : violations (applyEdit c0.state.q ed) ⊆ V0 :=
        hdsub_c.trans hsub
      have hdH : c0.state.H ∪ (c0.state.V \ violations (applyEdit c0.state.q ed)) =
          V0 \ violations (applyEdit c0.state.q ed) := by
        rw [hH]
        ext x
        have h1 : x ∈ c0.state.V → x ∈ V0 := fun hx => hsub hx
        have h2 : x ∈ violations (applyEdit c0.state.q ed) → x ∈ c0.state.V :=
          fun hx => hdsub_c hx
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      simp only [recordedNext, hg] at ih ⊢
      obtain ⟨hfsub, hfH, hfcard⟩ := ih trivial hdsub hdH
      have hcard_step : (violations (applyEdit c0.state.q ed)).card + 1 = c0.state.V.card := by
        rw [hdV]
        exact Finset.card_erase_add_one hmem
      refine ⟨hfsub, hfH, ?_⟩
      omega

theorem exactProgress : ExactProgress := by
  intro K q P z hz
  obtain ⟨z', hz', hex, -, -⟩ := run_spec environment K q (violations q) P rfl
  rw [hz] at hz'
  cases hz'
  obtain ⟨hsub, hH, hcard⟩ :=
    exactProgress_aux (V0 := violations q) hex rfl subset_rfl (by simp [init])
  simp only [init] at hcard
  have hcardH : countAccept z.log = z.last.state.H.card := by
    have hsdiff := Finset.card_sdiff_add_card_inter (violations q) z.last.state.V
    have hinter : violations q ∩ z.last.state.V = z.last.state.V :=
      Finset.inter_eq_right.mpr hsub
    rw [hinter, ← hH] at hsdiff
    omega
  exact ⟨hsub, hH, hcard, hcardH⟩

private lemma unavailablePersists_aux {K : Nat} {q : Query} {i : Site}
    {c d : Cursor Query Key} {es : List (Event Query Key Edit Bool)}
    (hex : Execution environment K c es d)
    (hno : ∀ role, ¬ Exposes role (atSite q i).column)
    (hat : atSite c.state.q i = atSite q i)
    (hV : c.state.V = violations c.state.q) :
    atSite d.state.q i = atSite q i ∧ d.state.V = violations d.state.q := by
  induction hex with
  | nil c => exact ⟨hat, hV⟩
  | cons hen hadv rest ih =>
    rename_i c0 d0 f0 e0 es0
    have hd : d0 = recordedNext c0 ⟨e0.reply, gate environment c0.state e0.reply⟩ :=
      (Prod.mk.inj hadv).2.symm
    subst hd
    cases hg : gate environment c0.state e0.reply with
    | reject why =>
      simp only [recordedNext, hg] at ih
      exact ih hat hV
    | accept L t =>
      obtain ⟨ed, h, hed, -, -, rfl⟩ := accept_inv hg
      have happ : Applicable c0.state.q ed := (candidates c0.state.q ed).mp hed
      have hne : atSite c0.state.q i ≠ ed.source := by
        intro hsrc
        apply hno ed.owner
        rw [← hat, hsrc]
        exact happ.2.2
      have hat' : atSite (applyEdit c0.state.q ed) i = atSite q i := by
        rw [atSite_applyEdit, rebind, if_neg hne, hat]
      simp only [recordedNext, hg] at ih
      exact ih hat' trivial

theorem unavailablePersists : UnavailablePersists := by
  intro K q P z i hz hno
  obtain ⟨z', hz', hex, -, hterm⟩ := run_spec environment K q (violations q) P rfl
  rw [hz] at hz'
  cases hz'
  obtain ⟨hat, hV⟩ := unavailablePersists_aux hex hno rfl rfl
  have hnb : ¬ Bound (atSite q i) := by
    rintro ⟨r, hr, -⟩
    exact hno r hr.2
  have hmem : Key.unbound (atSite q i) ∈ z.last.state.V := by
    rw [hV]
    exact (detection z.last.state.q (atSite q i)).mpr ⟨⟨i, hat⟩, hnb⟩
  have hne : z.last.state.V ≠ ∅ := by
    intro hemp
    rw [hemp] at hmem
    simp at hmem
  have htag : z.tag = .exhausted := by
    rcases hterm with ⟨-, hemp⟩ | ⟨htag, -, -⟩
    · exact absurd hemp hne
    · exact htag
  exact ⟨htag, hat, hmem⟩

theorem edit_eq_of_applyEdit_eq {q : Query} {e1 e2 : Edit}
    (h1 : Applicable q e1) (h2 : Applicable q e2)
    (heq : applyEdit q e1 = applyEdit q e2) : e1 = e2 := by
  obtain ⟨i, hi⟩ := h2.1
  have hsite : atSite (applyEdit q e1) i = atSite (applyEdit q e2) i :=
    congrArg (fun q' => atSite q' i) heq
  rw [atSite_applyEdit, atSite_applyEdit, hi, rebind, rebind, if_pos rfl] at hsite
  have hsrc : e1.source = e2.source := by
    by_contra hne
    have hne' : e2.source ≠ e1.source := fun h => hne h.symm
    rw [if_neg hne'] at hsite
    have hbt : Bound (target e2) := bound_target e2 h2.2.2
    rw [← hsite] at hbt
    exact h2.2.1 hbt
  rw [if_pos hsrc.symm] at hsite
  have hown : e1.owner = e2.owner := by
    have hq := congrArg Ref.qualifier hsite
    simp only [target, Option.some.injEq] at hq
    exact hq
  cases e1
  cases e2
  simp_all

theorem takes_of {s : State Query Key} {e : Edit}
    (hV : s.V = violations s.q) (happ : Applicable s.q e)
    (hd : Disjoint (violations (applyEdit s.q e)) s.H) :
    takes s e ⟨applyEdit s.q e, violations (applyEdit s.q e),
      s.H ∪ (s.V \ violations (applyEdit s.q e))⟩ := by
  have he : e ∈ choices s.q := (candidates s.q e).mpr happ
  have hviol : violations (applyEdit s.q e) = (violations s.q).erase (Key.unbound e.source) :=
    (r2 s.q e happ).2
  have hmem : Key.unbound e.source ∈ violations s.q :=
    (detection s.q e.source).mpr ⟨happ.1, happ.2.1⟩
  have hlt : (violations (applyEdit s.q e)).card < s.V.card := by
    rw [hviol, hV]
    exact Finset.card_erase_lt_of_mem hmem
  have hM : ∃ M ∈ environment.enumerate s.q (applyEdit s.q e) false,
      Pass environment s.q (applyEdit s.q e) M := by
    refine ⟨{e}, ?_, Finset.singleton_nonempty e, ?_, ?_⟩
    · simp only [environment, Bool.false_eq_true, ↓reduceIte, plans]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    · exact Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr he)
    · simp only [environment, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨e, he, rfl, rfl⟩
  obtain ⟨L, hg⟩ := gate_accepts_of environment (s := s) (tq := applyEdit s.q e) (h := false)
    rfl hlt hd hM
  obtain ⟨e', h', he', hL, hr, -⟩ := accept_inv hg
  simp only [Reply.candidate.injEq] at hr
  have heeq : e' = e :=
    edit_eq_of_applyEdit_eq ((candidates s.q e').mp he') happ hr.1.symm
  subst heeq
  subst hL
  exact hg

private lemma applicable_applyEdit_of_ne {q : Query} {a b : Edit}
    (hb : Applicable q b) (hne : a.source ≠ b.source) :
    Applicable (applyEdit q a) b := by
  obtain ⟨⟨i, hi⟩, hnb, hexp⟩ := hb
  refine ⟨⟨i, ?_⟩, hnb, hexp⟩
  rw [atSite_applyEdit, rebind, hi, if_neg hne.symm]

private lemma rebind_comm {q : Query} {a b : Edit}
    (ha : Applicable q a) (hb : Applicable q b) (hne : a.source ≠ b.source) (x : Ref) :
    rebind b (rebind a x) = rebind a (rebind b x) := by
  have hta : target a ≠ b.source := by
    intro h
    have hbt := bound_target a ha.2.2
    rw [h] at hbt
    exact hb.2.1 hbt
  have htb : target b ≠ a.source := by
    intro h
    have hbt := bound_target b hb.2.2
    rw [h] at hbt
    exact ha.2.1 hbt
  unfold rebind
  by_cases hxa : x = a.source
  · subst hxa
    rw [if_pos rfl, if_neg hta, if_neg hne, if_pos rfl]
  · by_cases hxb : x = b.source
    · subst hxb
      rw [if_neg hxa, if_pos rfl, if_neg htb]
    · rw [if_neg hxa, if_neg hxb, if_neg hxa]

private lemma applyEdit_comm {q : Query} {a b : Edit}
    (ha : Applicable q a) (hb : Applicable q b) (hne : a.source ≠ b.source) :
    applyEdit (applyEdit q a) b = applyEdit (applyEdit q b) a := by
  cases q
  simp only [applyEdit, Query.mk.injEq, and_true]
  exact ⟨rebind_comm ha hb hne _, rebind_comm ha hb hne _, rebind_comm ha hb hne _⟩

private lemma sdiff_erase_of_mem {α : Type} [DecidableEq α] {s : Finset α} {x : α} (hx : x ∈ s) :
    s \ s.erase x = {x} := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hnot⟩
    by_contra hne
    exact hnot ⟨hne, hy⟩
  · rintro rfl
    exact ⟨hx, fun ⟨hne, _⟩ => hne rfl⟩

theorem independentDiamond : IndependentDiamond := by
  intro q a b ha hb hne
  let s : State Query Key := (init q (violations q)).state
  let qa : Query := applyEdit q a
  let qb : Query := applyEdit q b
  let qab : Query := applyEdit qa b
  let ka : Key := Key.unbound a.source
  let kb : Key := Key.unbound b.source
  have hka : ka ∈ violations q := (detection q a.source).mpr ⟨ha.1, ha.2.1⟩
  have hkb : kb ∈ violations q := (detection q b.source).mpr ⟨hb.1, hb.2.1⟩
  have hkne : ka ≠ kb := fun h => hne (Key.unbound.inj h)
  have hcomm : applyEdit qb a = qab := (applyEdit_comm ha hb hne).symm
  have hVa : violations qa = (violations q).erase ka := (r2 q a ha).2
  have hVb : violations qb = (violations q).erase kb := (r2 q b hb).2
  have hb' : Applicable qa b := applicable_applyEdit_of_ne hb hne
  have ha' : Applicable qb a := applicable_applyEdit_of_ne ha hne.symm
  have hVab : violations qab = ((violations q).erase ka).erase kb := by
    rw [(r2 qa b hb').2, hVa]
  have hVba : violations (applyEdit qb a) = ((violations q).erase kb).erase ka := by
    rw [(r2 qb a ha').2, hVb]
  let u : State Query Key := ⟨qa, violations qa, {ka}⟩
  let v : State Query Key := ⟨qb, violations qb, {kb}⟩
  let t : State Query Key := ⟨qab, violations qab, {ka, kb}⟩
  refine ⟨u, v, t, ?_, ?_, ?_, ?_, rfl, hcomm.symm, rfl⟩
  · have hu : takes s a ⟨qa, violations qa, ∅ ∪ (violations q \ violations qa)⟩ :=
      takes_of (s := s) (e := a) rfl ha (Finset.disjoint_empty_right _)
    have hH : ∅ ∪ (violations q \ violations qa) = ({ka} : Finset Key) := by
      rw [Finset.empty_union, hVa, sdiff_erase_of_mem hka]
    simpa [u, hH] using hu
  · have hv : takes s b ⟨qb, violations qb, ∅ ∪ (violations q \ violations qb)⟩ :=
      takes_of (s := s) (e := b) rfl hb (Finset.disjoint_empty_right _)
    have hH : ∅ ∪ (violations q \ violations qb) = ({kb} : Finset Key) := by
      rw [Finset.empty_union, hVb, sdiff_erase_of_mem hkb]
    simpa [v, hH] using hv
  · have hdisj : Disjoint (violations qab) {ka} := by
      rw [Finset.disjoint_singleton_right, hVab]
      simp
    have hut : takes u b ⟨qab, violations qab, {ka} ∪ (violations qa \ violations qab)⟩ :=
      takes_of (s := u) (e := b) rfl hb' hdisj
    have hkb_qa : kb ∈ violations qa := by
      rw [hVa, Finset.mem_erase]
      exact ⟨hkne.symm, hkb⟩
    have hH : ({ka} : Finset Key) ∪ (violations qa \ violations qab) = {ka, kb} := by
      rw [(r2 qa b hb').2, sdiff_erase_of_mem hkb_qa]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    simpa [t, hH] using hut
  · have hdisj : Disjoint (violations (applyEdit qb a)) {kb} := by
      rw [Finset.disjoint_singleton_right, hVba]
      simp
    have hvt : takes v a ⟨applyEdit qb a, violations (applyEdit qb a),
        {kb} ∪ (violations qb \ violations (applyEdit qb a))⟩ :=
      takes_of (s := v) (e := a) rfl ha' hdisj
    have hka_qb : ka ∈ violations qb := by
      rw [hVb, Finset.mem_erase]
      exact ⟨hkne, hka⟩
    have hH : ({kb} : Finset Key) ∪ (violations qb \ violations (applyEdit qb a)) = {ka, kb} := by
      rw [(r2 qb a ha').2, sdiff_erase_of_mem hka_qb]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      tauto
    rw [hH, hcomm] at hvt
    exact hvt

private def idRef : Ref := ⟨none, "id"⟩
private def eitherViol : Finset Key := {Key.unbound idRef}
private def editFloor : Edit := ⟨idRef, .floor⟩
private def editBuilding : Edit := ⟨idRef, .building⟩

private lemma violations_eitherId : violations eitherId = eitherViol := by
  decide

private lemma violations_repaired : violations repaired = ∅ := by
  decide

private lemma violations_buildingId : violations buildingId = ∅ := by
  decide

theorem ambiguityWitness : AmbiguityWitness := by
  have han0 : environment.analyze eitherId = some eitherViol :=
    congrArg some violations_eitherId
  have hne0 : eitherViol.Nonempty := Finset.singleton_nonempty _
  refine ⟨?_, ?_, by decide⟩
  · have han1 : environment.analyze repaired = some ∅ :=
      congrArg some violations_repaired
    have henum : ({editFloor} : Finset Edit) ∈ environment.enumerate eitherId repaired false := by
      decide
    have hpass : Pass environment eitherId repaired {editFloor} :=
      ⟨Finset.singleton_nonempty _, by decide, by decide⟩
    obtain ⟨z, hrun, -, htag, hlast⟩ :=
      k1c environment 1 eitherId eitherViol (fun _ _ => .candidate repaired false)
        repaired false {editFloor} Nat.zero_lt_one han0 hne0 rfl han1 henum hpass
    exact ⟨fun _ _ => .candidate repaired false, z, hrun, htag, by rw [hlast]⟩
  · have han1 : environment.analyze buildingId = some ∅ :=
      congrArg some violations_buildingId
    have henum : ({editBuilding} : Finset Edit) ∈ environment.enumerate eitherId buildingId false := by
      decide
    have hpass : Pass environment eitherId buildingId {editBuilding} :=
      ⟨Finset.singleton_nonempty _, by decide, by decide⟩
    obtain ⟨z, hrun, -, htag, hlast⟩ :=
      k1c environment 1 eitherId eitherViol (fun _ _ => .candidate buildingId false)
        buildingId false {editBuilding} Nat.zero_lt_one han0 hne0 rfl han1 henum hpass
    exact ⟨fun _ _ => .candidate buildingId false, z, hrun, htag, by rw [hlast]⟩

end PostSQLFix.Extensions.Binding.Proofs
