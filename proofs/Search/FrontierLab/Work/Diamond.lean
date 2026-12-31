import FrontierLab.Diamond
set_option autoImplicit false
namespace FrontierLab.Diamond.Proof
open Suite PostSQLFix.Transport Recovery Replay DFS Dominance

/-! ### Basic evaluation lemmas -/

private lemma keys_emptyMap (w : Finset Nat) : keys emptyMap w = w := by
  ext x
  simp [keys, key, emptyMap]

private lemma active_emptyMap (r h : Finset Nat) : active ⟨r, emptyMap, h⟩ = r :=
  keys_emptyMap r

private lemma prepare_emptyMap_nil (r h w : Finset Nat) :
    prepare ⟨r, emptyMap, h⟩ w [] = some emptyMap := by
  simp [prepare, stage]

private lemma commit_emptyMap_nil (r h w : Finset Nat) :
    commit ⟨r, emptyMap, h⟩ w [] =
      if w.card < r.card ∧ Disjoint w h then some ⟨w, emptyMap, h ∪ (r \ w)⟩ else none := by
  simp [commit, prepare_emptyMap_nil, keys_emptyMap, active_emptyMap]

private lemma analyze_q0 : world.analyze q0 = facts [0,1,2,3] [addrA,addrB] := by decide
private lemma analyze_qA : world.analyze qA = facts [0,1,4] [addrB] := by decide
private lemma analyze_qB : world.analyze qB = facts [0,1,5] [addrA] := by decide
private lemma analyze_qAB : world.analyze qAB = facts [0,1] [addrC] := by decide
private lemma analyze_qC : world.analyze qC = facts [4] [addrD] := by decide
private lemma analyze_qD : world.analyze qD = facts [] [] := by decide

private lemma compile_q0_qA : world.compile q0 qA = some ⟨[packet],[]⟩ := by decide
private lemma compile_q0_qB : world.compile q0 qB = some ⟨[packet],[]⟩ := by decide
private lemma compile_qA_qAB : world.compile qA qAB = some ⟨[packet],[]⟩ := by decide
private lemma compile_qB_qAB : world.compile qB qAB = some ⟨[packet],[]⟩ := by decide
private lemma compile_qAB_qC : world.compile qAB qC = some ⟨[packet],[]⟩ := by decide
private lemma compile_qC_qD : world.compile qC qD = some ⟨[packet],[]⟩ := by decide

private lemma structural_a :
    structural world q0 qA ⟨[0,1,2,3].map occ, [addrA,addrB].map op⟩
      ⟨[0,1,4].map occ, [addrB].map op⟩ ⟨[packet],[]⟩ a.offer.script = true := by decide

private lemma structural_b :
    structural world q0 qB ⟨[0,1,2,3].map occ, [addrA,addrB].map op⟩
      ⟨[0,1,5].map occ, [addrA].map op⟩ ⟨[packet],[]⟩ b.offer.script = true := by decide

private lemma structural_ab :
    structural world qA qAB ⟨[0,1,4].map occ, [addrB].map op⟩
      ⟨[0,1].map occ, [addrC].map op⟩ ⟨[packet],[]⟩ ab.offer.script = true := by decide

private lemma structural_ba :
    structural world qB qAB ⟨[0,1,5].map occ, [addrA].map op⟩
      ⟨[0,1].map occ, [addrC].map op⟩ ⟨[packet],[]⟩ ba.offer.script = true := by decide

private lemma structural_c :
    structural world qAB qC ⟨[0,1].map occ, [addrC].map op⟩
      ⟨[4].map occ, [addrD].map op⟩ ⟨[packet],[]⟩ c.offer.script = true := by decide

private lemma structural_d :
    structural world qC qD ⟨[4].map occ, [addrD].map op⟩
      ⟨[].map occ, [].map op⟩ ⟨[packet],[]⟩ d.offer.script = true := by decide

private lemma raw_facts_q0 : raw ⟨[0,1,2,3].map occ, [addrA,addrB].map op⟩ = {0,1,2,3} := by decide
private lemma raw_facts_qA : raw ⟨[0,1,4].map occ, [addrB].map op⟩ = {0,1,4} := by decide
private lemma raw_facts_qB : raw ⟨[0,1,5].map occ, [addrA].map op⟩ = {0,1,5} := by decide
private lemma raw_facts_qAB : raw ⟨[0,1].map occ, [addrC].map op⟩ = {0,1} := by decide
private lemma raw_facts_qC : raw ⟨[4].map occ, [addrD].map op⟩ = {4} := by decide
private lemma raw_facts_qD : raw ⟨[].map occ, [].map op⟩ = ∅ := by decide

private lemma stagePlan_emptyMap {s : Session} {o : Offer} {a b : Analysis} {ev : Evidence}
    {r h w : Finset Nat}
    (hs : s.ledger = ⟨r, emptyMap, h⟩)
    (hsrc : o.source = s.current)
    (ha : world.analyze s.current = some a)
    (hrawA : raw a = r)
    (hb : world.analyze o.sql = some b)
    (hrawB : raw b = w)
    (hev : world.compile s.current o.sql = some ev)
    (htrans : ev.transport = [])
    (hstr : structural world s.current o.sql a b ev o.script = true) :
    stagePlan world s o =
      if w.card < r.card ∧ Disjoint w h then some ⟨w, emptyMap, h ∪ (r \ w)⟩ else none := by
  unfold stagePlan
  simp [hs, hsrc, ha, hrawA, hb, hrawB, hev, htrans, hstr, commit_emptyMap_nil]

/-! ### Explicit sessions along the diamond -/

private def rcptD : ProofOfRun := ⟨11,7,q0,qD,.rows⟩
private def sA : Session := ⟨q0,qA,⟨{0,1,4},emptyMap,{2,3}⟩,none⟩
private def sL : Session := ⟨q0,qAB,⟨{0,1},emptyMap,{2,3,4}⟩,none⟩
private def sB : Session := ⟨q0,qB,⟨{0,1,5},emptyMap,{2,3}⟩,none⟩
private def sR : Session := ⟨q0,qAB,⟨{0,1},emptyMap,{2,3,5}⟩,none⟩
private def sC : Session := ⟨q0,qC,⟨{4},emptyMap,{0,1,2,3,5}⟩,none⟩
private def sD : Session := ⟨q0,qD,⟨∅,emptyMap,{0,1,2,3,4,5}⟩,some rcptD⟩

private lemma accept_dirty {s : Session} {o : Offer} {r : Option ProofOfRun} {u : Snapshot}
    (hsp : stagePlan world s o = some u) (hne : active u ≠ ∅) :
    accept world s o r = some ⟨s.initial, o.sql, u, none⟩ := by
  unfold accept
  rw [hsp]
  change (if active u = ∅ then _ else some (Session.mk s.initial o.sql u none)) = _
  rw [if_neg hne]

private lemma accept_clean {s : Session} {o : Offer} {a : ProofOfRun} {u : Snapshot}
    (hsp : stagePlan world s o = some u) (hemp : active u = ∅)
    (hu : usable world s.initial o.sql a = true) :
    accept world s o (some a) = some ⟨s.initial, o.sql, u, some a⟩ := by
  unfold accept
  rw [hsp]
  change (if active u = ∅ then if usable world s.initial o.sql a = true
    then some (Session.mk s.initial o.sql u (some a)) else none else _) = _
  rw [if_pos hemp, if_pos hu]

private lemma accept_a : accept world root a.offer a.proofOfRun = some sA := by
  have hsp : stagePlan world root a.offer = some sA.ledger := by
    rw [stagePlan_emptyMap (s := root) (o := a.offer) rfl rfl analyze_q0 raw_facts_q0
      analyze_qA raw_facts_qA compile_q0_qA rfl structural_a]
    have hc : ({0,1,4} : Finset Nat).card < ({0,1,2,3} : Finset Nat).card ∧
        Disjoint ({0,1,4} : Finset Nat) ∅ := by decide
    have hh : (∅ : Finset Nat) ∪ ({0,1,2,3} \ {0,1,4}) = {2,3} := by decide
    rw [if_pos hc, hh]; rfl
  have hne : active sA.ledger ≠ ∅ := by rw [sA, active_emptyMap]; decide
  exact accept_dirty hsp hne

private lemma accept_ab : accept world sA ab.offer ab.proofOfRun = some sL := by
  have hsp : stagePlan world sA ab.offer = some sL.ledger := by
    rw [stagePlan_emptyMap (s := sA) (o := ab.offer) rfl rfl analyze_qA raw_facts_qA
      analyze_qAB raw_facts_qAB compile_qA_qAB rfl structural_ab]
    have hc : ({0,1} : Finset Nat).card < ({0,1,4} : Finset Nat).card ∧
        Disjoint ({0,1} : Finset Nat) {2,3} := by decide
    have hh : ({2,3} : Finset Nat) ∪ ({0,1,4} \ {0,1}) = {2,3,4} := by decide
    rw [if_pos hc, hh]; rfl
  have hne : active sL.ledger ≠ ∅ := by rw [sL, active_emptyMap]; decide
  exact accept_dirty hsp hne

private lemma accept_b : accept world root b.offer b.proofOfRun = some sB := by
  have hsp : stagePlan world root b.offer = some sB.ledger := by
    rw [stagePlan_emptyMap (s := root) (o := b.offer) rfl rfl analyze_q0 raw_facts_q0
      analyze_qB raw_facts_qB compile_q0_qB rfl structural_b]
    have hc : ({0,1,5} : Finset Nat).card < ({0,1,2,3} : Finset Nat).card ∧
        Disjoint ({0,1,5} : Finset Nat) ∅ := by decide
    have hh : (∅ : Finset Nat) ∪ ({0,1,2,3} \ {0,1,5}) = {2,3} := by decide
    rw [if_pos hc, hh]; rfl
  have hne : active sB.ledger ≠ ∅ := by rw [sB, active_emptyMap]; decide
  exact accept_dirty hsp hne

private lemma accept_ba : accept world sB ba.offer ba.proofOfRun = some sR := by
  have hsp : stagePlan world sB ba.offer = some sR.ledger := by
    rw [stagePlan_emptyMap (s := sB) (o := ba.offer) rfl rfl analyze_qB raw_facts_qB
      analyze_qAB raw_facts_qAB compile_qB_qAB rfl structural_ba]
    have hc : ({0,1} : Finset Nat).card < ({0,1,5} : Finset Nat).card ∧
        Disjoint ({0,1} : Finset Nat) {2,3} := by decide
    have hh : ({2,3} : Finset Nat) ∪ ({0,1,5} \ {0,1}) = {2,3,5} := by decide
    rw [if_pos hc, hh]; rfl
  have hne : active sR.ledger ≠ ∅ := by rw [sR, active_emptyMap]; decide
  exact accept_dirty hsp hne

private lemma accept_c_left : accept world sL c.offer c.proofOfRun = none := by
  have hsp : stagePlan world sL c.offer = none := by
    rw [stagePlan_emptyMap (s := sL) (o := c.offer) rfl rfl analyze_qAB raw_facts_qAB
      analyze_qC raw_facts_qC compile_qAB_qC rfl structural_c]
    have hc : ¬ (({4} : Finset Nat).card < ({0,1} : Finset Nat).card ∧
        Disjoint ({4} : Finset Nat) {2,3,4}) := by decide
    rw [if_neg hc]
  simp [accept, hsp]

private lemma accept_c_right : accept world sR c.offer c.proofOfRun = some sC := by
  have hsp : stagePlan world sR c.offer = some sC.ledger := by
    rw [stagePlan_emptyMap (s := sR) (o := c.offer) rfl rfl analyze_qAB raw_facts_qAB
      analyze_qC raw_facts_qC compile_qAB_qC rfl structural_c]
    have hc : ({4} : Finset Nat).card < ({0,1} : Finset Nat).card ∧
        Disjoint ({4} : Finset Nat) {2,3,5} := by decide
    have hh : ({2,3,5} : Finset Nat) ∪ ({0,1} \ {4}) = {0,1,2,3,5} := by decide
    rw [if_pos hc, hh]; rfl
  have hne : active sC.ledger ≠ ∅ := by rw [sC, active_emptyMap]; decide
  exact accept_dirty hsp hne

private lemma accept_d : accept world sC d.offer d.proofOfRun = some sD := by
  have hsp : stagePlan world sC d.offer = some sD.ledger := by
    rw [stagePlan_emptyMap (s := sC) (o := d.offer) rfl rfl analyze_qC raw_facts_qC
      analyze_qD raw_facts_qD compile_qC_qD rfl structural_d]
    have hc : (∅ : Finset Nat).card < ({4} : Finset Nat).card ∧
        Disjoint (∅ : Finset Nat) {0,1,2,3,5} := by decide
    have hh : ({0,1,2,3,5} : Finset Nat) ∪ ({4} \ ∅) = {0,1,2,3,4,5} := by decide
    rw [if_pos hc, hh]; rfl
  have hemp : active sD.ledger = ∅ := by rw [sD, active_emptyMap]
  have hr : d.proofOfRun = some rcptD := by decide
  have hu : usable world q0 qD rcptD = true := by decide
  rw [hr]
  exact accept_clean hsp hemp hu

private lemma left_eq : left = some sL := by
  simp [left, follow, applyOne, List.foldlM, accept_a, accept_ab]

private lemma right_eq : right = some sR := by
  simp [right, follow, applyOne, List.foldlM, accept_b, accept_ba]

/-! ### Goals 1–6 -/

theorem reachable : ∃ l r, left = some l ∧ right = some r ∧
    l.current = qAB ∧ r.current = qAB ∧ synced world l ∧ synced world r := by
  refine ⟨sL, sR, left_eq, right_eq, rfl, rfl, ?_, ?_⟩
  · exact Suite.Solution.all.integration.fresh _ _ _ _ _ accept_ab
  · exact Suite.Solution.all.integration.fresh _ _ _ _ _ accept_ba

theorem history : ∀ l r, left = some l → right = some r →
    l.ledger.raw = r.ledger.raw ∧ l.ledger.names = r.ledger.names ∧
    l.ledger.history = {2,3,4} ∧ r.ledger.history = {2,3,5} := by
  intro l r hl hr
  rw [left_eq] at hl; rw [right_eq] at hr
  cases hl; cases hr
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem incomparable : ∀ l r, left = some l → right = some r → ¬ Sim l r ∧ ¬ Sim r l := by
  intro l r hl hr
  rw [left_eq] at hl; rw [right_eq] at hr
  cases hl; cases hr
  constructor
  · intro h
    have hsub : ({2,3,4} : Finset Nat) ⊆ {2,3,5} := h.2.2.2.2.2
    have h4 : (4 : Nat) ∈ ({2,3,5} : Finset Nat) := hsub (by decide)
    exact absurd h4 (by decide)
  · intro h
    have hsub : ({2,3,5} : Finset Nat) ⊆ {2,3,4} := h.2.2.2.2.2
    have h5 : (5 : Nat) ∈ ({2,3,4} : Finset Nat) := hsub (by decide)
    exact absurd h5 (by decide)

private lemma output_sD : output world sD = qD := by
  have hemp : active sD.ledger = ∅ := active_emptyMap ∅ {0,1,2,3,4,5}
  have hu : usable world q0 qD rcptD = true := by decide
  unfold output
  rw [hemp]
  simp [sD, hu]

theorem obstruction : (follow world root [a,ab,c]).isSome = false ∧ wins world root [b,ba,c,d] qD := by
  constructor
  · simp [follow, applyOne, List.foldlM, accept_a, accept_ab, accept_c_left]
  · refine ⟨sD, ?_, active_emptyMap ∅ {0,1,2,3,4,5}, output_sD⟩
    simp [follow, applyOne, List.foldlM, accept_b, accept_ba, accept_c_right, accept_d]

theorem unsoundKey : ∃ l r, left = some l ∧ right = some r ∧
    Replay.edge keyPair l qC = Replay.edge keyPair r qC ∧ applyOne world l c = none ∧ (applyOne world r c).isSome := by
  refine ⟨sL, sR, left_eq, right_eq, rfl, accept_c_left, ?_⟩
  simp [applyOne, accept_c_right]

theorem cacheSeparates : ∀ l r, left = some l → right = some r →
    Cache.Bad world ⟨l,c.offer,c.proofOfRun⟩ ∧
    ¬ Cache.Hit [⟨l,c.offer,c.proofOfRun⟩] ⟨r,c.offer,c.proofOfRun⟩ := by
  intro l r hl hr
  rw [left_eq] at hl; rw [right_eq] at hr
  cases hl; cases hr
  refine ⟨accept_c_left, ?_⟩
  intro hhit
  rcases hhit with ⟨p, hp, hcov⟩
  simp only [List.mem_singleton] at hp
  subst hp
  exact (incomparable sL sR left_eq right_eq).1 hcov.2.2

/-! ### Replay & DFS helpers -/

private lemma idOf_q0 : idOf q0 = 0 := by decide
private lemma idOf_qA : idOf qA = 1 := by decide
private lemma idOf_qB : idOf qB = 2 := by decide
private lemma idOf_qAB : idOf qAB = 3 := by decide
private lemma idOf_qC : idOf qC = 4 := by decide
private lemma idOf_qD : idOf qD = 5 := by decide

private def tA : Trial := ⟨a, false⟩
private def tB : Trial := ⟨b, false⟩
private def tAB : Trial := ⟨ab, false⟩
private def tBA : Trial := ⟨ba, false⟩
private def tC : Trial := ⟨c, false⟩
private def tD : Trial := ⟨d, false⟩

private lemma menu_root : menu root = [tA, tB] := by
  have h0 : (a.offer.source == q0) = true := by decide
  have h1 : (b.offer.source == q0) = true := by decide
  have h2 : (ab.offer.source == q0) = false := by decide
  have h3 : (ba.offer.source == q0) = false := by decide
  have h4 : (c.offer.source == q0) = false := by decide
  have h5 : (d.offer.source == q0) = false := by decide
  simp only [menu, root, List.filterMap, h0, h1, h2, h3, h4, h5]
  rfl

private lemma menu_sA : menu sA = [tAB] := by
  have h0 : (a.offer.source == qA) = false := by decide
  have h1 : (b.offer.source == qA) = false := by decide
  have h2 : (ab.offer.source == qA) = true := by decide
  have h3 : (ba.offer.source == qA) = false := by decide
  have h4 : (c.offer.source == qA) = false := by decide
  have h5 : (d.offer.source == qA) = false := by decide
  simp only [menu, sA, List.filterMap, h0, h1, h2, h3, h4, h5]
  rfl

private lemma menu_sB : menu sB = [tBA] := by
  have h0 : (a.offer.source == qB) = false := by decide
  have h1 : (b.offer.source == qB) = false := by decide
  have h2 : (ab.offer.source == qB) = false := by decide
  have h3 : (ba.offer.source == qB) = true := by decide
  have h4 : (c.offer.source == qB) = false := by decide
  have h5 : (d.offer.source == qB) = false := by decide
  simp only [menu, sB, List.filterMap, h0, h1, h2, h3, h4, h5]
  rfl

private lemma menu_sR : menu sR = [tC] := by
  have h0 : (a.offer.source == qAB) = false := by decide
  have h1 : (b.offer.source == qAB) = false := by decide
  have h2 : (ab.offer.source == qAB) = false := by decide
  have h3 : (ba.offer.source == qAB) = false := by decide
  have h4 : (c.offer.source == qAB) = true := by decide
  have h5 : (d.offer.source == qAB) = false := by decide
  simp only [menu, sR, List.filterMap, h0, h1, h2, h3, h4, h5]
  rfl

private lemma menu_sC : menu sC = [tD] := by
  have h0 : (a.offer.source == qC) = false := by decide
  have h1 : (b.offer.source == qC) = false := by decide
  have h2 : (ab.offer.source == qC) = false := by decide
  have h3 : (ba.offer.source == qC) = false := by decide
  have h4 : (c.offer.source == qC) = false := by decide
  have h5 : (d.offer.source == qC) = true := by decide
  simp only [menu, sC, List.filterMap, h0, h1, h2, h3, h4, h5]
  rfl

private def cp1 : Checkpoint := ⟨sA, [root], 0, [0], [(0,1)]⟩
private def cp2 : Checkpoint := ⟨sL, [sA, root], 0, [0,1], [(0,1),(1,3)]⟩
private def cpRefused : Checkpoint := ⟨sL, [sA, root], 1, [0,1,3], [(0,1),(1,3),(3,4)]⟩
private def cpDecline : Checkpoint := ⟨sL, [sA, root], 1, [0,1,3], [(0,1),(1,3)]⟩

private lemma step_some_grant {c : Checkpoint} {e : Event} {att : Attempt} {t : Session}
    (h1 : (e.state == c.parents.length && e.number == c.cursor + 1 && e.source == c.tip.current) = true)
    (h2 : (decide (active c.tip.ledger ≠ ∅) && decide (c.charges.count (keyPair.state c.tip.current) < 5)) = true)
    (h3 : e.grant = some att)
    (h4 : (e.draft == some att.offer.sql) = true)
    (h5 : accept world c.tip att.offer att.proofOfRun = some t)
    (h6 : decide (active t.ledger ≠ ∅) = true) :
    Replay.step world keyPair 5 c e = some (advance keyPair c e (some t)) := by
  unfold Replay.step
  rw [h1, h2, h3]
  dsimp only
  rw [h4]
  simp only [guard, ↓reduceIte, pure, bind, Option.bind_some, h5, h6]

private lemma step_none_grant {c : Checkpoint} {e : Event}
    (h1 : (e.state == c.parents.length && e.number == c.cursor + 1 && e.source == c.tip.current) = true)
    (h2 : (decide (active c.tip.ledger ≠ ∅) && decide (c.charges.count (keyPair.state c.tip.current) < 5)) = true)
    (h3 : e.grant = none) :
    Replay.step world keyPair 5 c e = some (advance keyPair c e none) := by
  unfold Replay.step
  rw [h1, h2, h3]
  simp only [guard, ↓reduceIte, pure, bind, Option.bind_some]

private lemma step_first : Replay.step world keyPair 5 (seed root) first = some cp1 := by
  have h1 : (first.state == (seed root).parents.length && first.number == (seed root).cursor + 1 &&
      first.source == (seed root).tip.current) = true := by decide
  have hact0 : active root.ledger ≠ ∅ := by rw [root, active_emptyMap]; decide
  have h2 : (decide (active (seed root).tip.ledger ≠ ∅) &&
      decide ((seed root).charges.count (keyPair.state (seed root).tip.current) < 5)) = true :=
    (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hact0, by simp [seed, keyPair, root, idOf_q0]⟩
  have h4 : (first.draft == some a.offer.sql) = true := by decide
  have hact1 : active sA.ledger ≠ ∅ := by rw [sA, active_emptyMap]; decide
  have h6 : decide (active sA.ledger ≠ ∅) = true := decide_eq_true hact1
  rw [step_some_grant h1 h2 rfl h4 accept_a h6]
  simp [advance, seed, first, note, Replay.edge, keyPair, root, idOf_q0, idOf_qA, cp1]

private lemma step_second : Replay.step world keyPair 5 cp1 second = some cp2 := by
  have h1 : (second.state == cp1.parents.length && second.number == cp1.cursor + 1 &&
      second.source == cp1.tip.current) = true := by decide
  have hact1 : active sA.ledger ≠ ∅ := by rw [sA, active_emptyMap]; decide
  have h2 : (decide (active cp1.tip.ledger ≠ ∅) &&
      decide (cp1.charges.count (keyPair.state cp1.tip.current) < 5)) = true :=
    (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hact1, by simp [cp1, keyPair, sA, idOf_qA]⟩
  have h4 : (second.draft == some ab.offer.sql) = true := by decide
  have hact2 : active sL.ledger ≠ ∅ := by rw [sL, active_emptyMap]; decide
  have h6 : decide (active sL.ledger ≠ ∅) = true := decide_eq_true hact2
  rw [step_some_grant h1 h2 rfl h4 accept_ab h6]
  simp [advance, cp1, second, note, Replay.edge, keyPair, sA, idOf_qA, idOf_qAB, cp2]

private lemma step_refused : Replay.step world keyPair 5 cp2 refused = some cpRefused := by
  have h1 : (refused.state == cp2.parents.length && refused.number == cp2.cursor + 1 &&
      refused.source == cp2.tip.current) = true := by decide
  have hact2 : active sL.ledger ≠ ∅ := by rw [sL, active_emptyMap]; decide
  have h2 : (decide (active cp2.tip.ledger ≠ ∅) &&
      decide (cp2.charges.count (keyPair.state cp2.tip.current) < 5)) = true :=
    (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hact2, by simp [cp2, keyPair, sL, idOf_qAB]⟩
  rw [step_none_grant h1 h2 rfl]
  simp [advance, cp2, refused, note, Replay.edge, keyPair, sL, idOf_qAB, idOf_qC, cpRefused]

private lemma step_decline : Replay.step world keyPair 5 cp2 decline = some cpDecline := by
  have h1 : (decline.state == cp2.parents.length && decline.number == cp2.cursor + 1 &&
      decline.source == cp2.tip.current) = true := by decide
  have hact2 : active sL.ledger ≠ ∅ := by rw [sL, active_emptyMap]; decide
  have h2 : (decide (active cp2.tip.ledger ≠ ∅) &&
      decide (cp2.charges.count (keyPair.state cp2.tip.current) < 5)) = true :=
    (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hact2, by simp [cp2, keyPair, sL, idOf_qAB]⟩
  rw [step_none_grant h1 h2 rfl]
  simp [advance, cp2, decline, note, keyPair, sL, idOf_qAB, cpDecline]

private lemma replay_refused :
    replay world keyPair 5 (seed root) [first, second, refused] = some cpRefused := by
  simp [replay, List.foldlM, step_first, step_second, step_refused]

private lemma replay_decline :
    replay world keyPair 5 (seed root) [first, second, decline] = some cpDecline := by
  simp [replay, List.foldlM, step_first, step_second, step_decline]

private lemma tick_of_not_live {g : Config} {m : Machine} (h : live g m = false) :
    tick g m = m := by
  unfold tick; rw [h]; rfl

private lemma iterate_of_not_live {g : Config} {m : Machine} (h : live g m = false) :
    ∀ n, iterate g m n = m
  | 0 => rfl
  | n + 1 => by simp only [iterate, iterate_of_not_live h n, tick_of_not_live h]

private lemma iterate_add (g : Config) (m : Machine) (n : Nat) :
    ∀ k, iterate g m (n + k) = iterate g (iterate g m n) k
  | 0 => rfl
  | k + 1 => by
      change tick g (iterate g m (n + k)) = tick g (iterate g (iterate g m n) k)
      rw [iterate_add g m n k]

private lemma finish_eq_of_le {g : Config} {m : Machine} {k : Nat}
    (hk : k ≤ potential g m) (hdead : live g (iterate g m k) = false) :
    DFS.finish g m = iterate g m k := by
  unfold DFS.finish
  have hsplit : potential g m = k + (potential g m - k) := (Nat.add_sub_of_le hk).symm
  rw [hsplit, iterate_add, iterate_of_not_live hdead]

private lemma tick_pop_depth {g : Config} {m : Machine} {p : Frame} {ps : List Frame}
    (hl : live g m = true) (htodo : m.todo = p :: ps) (hd : p.level ≥ g.depth) :
    tick g m = { m with todo := ps } := by
  unfold tick; rw [hl, htodo]; simp [hd]

private lemma tick_pop_empty {g : Config} {m : Machine} {p : Frame} {ps : List Frame}
    (hl : live g m = true) (htodo : m.todo = p :: ps) (hd : ¬ p.level ≥ g.depth)
    (hp : p.pending = []) :
    tick g m = { m with todo := ps } := by
  unfold tick; rw [hl, htodo]; simp [hd, hp]

private lemma tick_skip {g : Config} {m : Machine} {p : Frame} {ps : List Frame}
    {t : Trial} {ts : List Trial} {b : Bills}
    (hl : live g m = true) (htodo : m.todo = p :: ps) (hd : ¬ p.level ≥ g.depth)
    (hp : p.pending = t :: ts)
    (hdeb : debit g.lim m.core.bill (g.keys.state p.src.current) = some b)
    (hall : allowed g m p.src t = false) :
    tick g m = { m with todo := { p with pending := ts } :: ps } := by
  unfold tick; rw [hl, htodo]; simp [hd, hp, hdeb, hall]

private lemma tick_push {g : Config} {m : Machine} {p : Frame} {ps : List Frame}
    {t : Trial} {ts : List Trial} {b : Bills} {u : Session}
    (hl : live g m = true) (htodo : m.todo = p :: ps) (hd : ¬ p.level ≥ g.depth)
    (hp : p.pending = t :: ts)
    (hdeb : debit g.lim m.core.bill (g.keys.state p.src.current) = some b)
    (hall : allowed g m p.src t = true)
    (hout : outcome g p.src t = some u) (hne : active u.ledger ≠ ∅) :
    tick g m = ⟨⟨u :: m.core.saved, b⟩,
      freshFrame g u (p.level + 1) :: { p with pending := ts } :: ps,
      edgeId g p.src t :: m.seen,
      Entry.mk p.src p.level t (b.used (g.keys.state p.src.current)) (some u) :: m.log,
      none, false⟩ := by
  unfold tick; rw [hl, htodo]; simp [hd, hp, hdeb, hall, record, hout, hne]

private lemma tick_win {g : Config} {m : Machine} {p : Frame} {ps : List Frame}
    {t : Trial} {ts : List Trial} {b : Bills} {u : Session}
    (hl : live g m = true) (htodo : m.todo = p :: ps) (hd : ¬ p.level ≥ g.depth)
    (hp : p.pending = t :: ts)
    (hdeb : debit g.lim m.core.bill (g.keys.state p.src.current) = some b)
    (hall : allowed g m p.src t = true)
    (hout : outcome g p.src t = some u) (hemp : active u.ledger = ∅) :
    tick g m = ⟨⟨u :: m.core.saved, b⟩,
      { p with pending := ts } :: ps,
      edgeId g p.src t :: m.seen,
      Entry.mk p.src p.level t (b.used (g.keys.state p.src.current)) (some u) :: m.log,
      some u, false⟩ := by
  unfold tick; rw [hl, htodo]; simp [hd, hp, hdeb, hall, record, hout, hemp]

/-! ### Explicit billing and DFS trajectories -/

private def b0 : Bills := Meter.bills [0,1,3] []
private def b1 : Bills := ⟨4, fun j => if j = 0 then b0.used j + 1 else b0.used j, 1⟩
private def b2 : Bills := ⟨5, fun j => if j = 2 then b1.used j + 1 else b1.used j, 2⟩
private def b3 : Bills := ⟨6, fun j => if j = 3 then b2.used j + 1 else b2.used j, 3⟩
private def b4 : Bills := ⟨7, fun j => if j = 4 then b3.used j + 1 else b3.used j, 4⟩

private lemma b0_used_0 : b0.used 0 = 1 := by decide
private lemma b0_used_1 : b0.used 1 = 1 := by decide
private lemma b1_used_2 : b1.used 2 = 0 := by decide
private lemma b2_used_3 : b2.used 3 = 1 := by decide
private lemma b3_used_4 : b3.used 4 = 0 := by decide
private lemma b4_used_3 : b4.used 3 = 2 := by decide

private def eB : Entry := ⟨root, 0, tB, b1.used 0, some sB⟩
private def eBA : Entry := ⟨sB, 1, tBA, b2.used 2, some sR⟩
private def eC : Entry := ⟨sR, 2, tC, b3.used 3, some sC⟩
private def eD : Entry := ⟨sC, 3, tD, b4.used 4, some sD⟩

private def cfgDW (extra depth : Nat) : Config := ⟨world, keyPair, ⟨5, 20, extra⟩, depth, 2, menu⟩

private def dm0 : Machine :=
  ⟨⟨[sA, root], b0⟩, [⟨sA, 1, [tAB]⟩, ⟨root, 0, [tA, tB]⟩], [(0,1),(1,3)], [], none, false⟩
private def dm1 : Machine :=
  { dm0 with todo := [⟨sA, 1, []⟩, ⟨root, 0, [tA, tB]⟩] }
private def dm2 : Machine :=
  { dm0 with todo := [⟨root, 0, [tA, tB]⟩] }
private def dm3 : Machine :=
  { dm0 with todo := [⟨root, 0, [tB]⟩] }
private def dm4 : Machine :=
  ⟨⟨[sB, sA, root], b1⟩, [⟨sB, 1, [tBA]⟩, ⟨root, 0, []⟩],
    [(0,2),(0,1),(1,3)], [eB], none, false⟩
private def dm5 : Machine :=
  ⟨⟨[sR, sB, sA, root], b2⟩, [⟨sR, 2, [tC]⟩, ⟨sB, 1, []⟩, ⟨root, 0, []⟩],
    [(2,3),(0,2),(0,1),(1,3)], [eBA, eB], none, false⟩
private def dm6 : Machine :=
  ⟨⟨[sC, sR, sB, sA, root], b3⟩, [⟨sC, 3, [tD]⟩, ⟨sR, 2, []⟩, ⟨sB, 1, []⟩, ⟨root, 0, []⟩],
    [(3,4),(2,3),(0,2),(0,1),(1,3)], [eC, eBA, eB], none, false⟩
private def dm7 : Machine :=
  ⟨⟨[sD, sC, sR, sB, sA, root], b4⟩, [⟨sC, 3, []⟩, ⟨sR, 2, []⟩, ⟨sB, 1, []⟩, ⟨root, 0, []⟩],
    [(4,5),(3,4),(2,3),(0,2),(0,1),(1,3)], [eD, eC, eBA, eB], some sD, false⟩

private lemma start_cfgDW_decline (extra depth : Nat) :
    DFS.start (cfgDW extra depth) cpDecline = dm0 := by
  simp [DFS.start, cfgDW, cpDecline, frames, freshFrame, menu_sA, menu_root, b0, dm0]

private lemma potential_dm0 (extra depth : Nat) :
    potential (cfgDW extra depth) dm0 = 5 + extra * 3 := by
  simp [potential, mass, cfgDW, dm0, b0, Meter.bills]

private lemma debit_b0_1 {extra : Nat} (h : 0 < extra) :
    debit ⟨5, 20, extra⟩ b0 1 =
      some ⟨4, fun j => if j = 1 then b0.used j + 1 else b0.used j, 1⟩ := by
  unfold debit
  have hc : b0.spent < 20 ∧ b0.trials < extra ∧ b0.used 1 < 5 := by
    rw [b0_used_1]; exact ⟨by decide, h, by decide⟩
  rw [if_pos hc]; rfl

private lemma debit_b0_0 {extra : Nat} (h : 0 < extra) :
    debit ⟨5, 20, extra⟩ b0 0 = some b1 := by
  unfold debit
  have hc : b0.spent < 20 ∧ b0.trials < extra ∧ b0.used 0 < 5 := by
    rw [b0_used_0]; exact ⟨by decide, h, by decide⟩
  rw [if_pos hc]; rfl

private lemma debit_b1_2 {extra : Nat} (h : 1 < extra) :
    debit ⟨5, 20, extra⟩ b1 2 = some b2 := by
  unfold debit
  have hc : b1.spent < 20 ∧ b1.trials < extra ∧ b1.used 2 < 5 := by
    rw [b1_used_2]; exact ⟨by decide, h, by decide⟩
  rw [if_pos hc]; rfl

private lemma debit_b2_3 {extra : Nat} (h : 2 < extra) :
    debit ⟨5, 20, extra⟩ b2 3 = some b3 := by
  unfold debit
  have hc : b2.spent < 20 ∧ b2.trials < extra ∧ b2.used 3 < 5 := by
    rw [b2_used_3]; exact ⟨by decide, h, by decide⟩
  rw [if_pos hc]; rfl

private lemma debit_b3_4 {extra : Nat} (h : 3 < extra) :
    debit ⟨5, 20, extra⟩ b3 4 = some b4 := by
  unfold debit
  have hc : b3.spent < 20 ∧ b3.trials < extra ∧ b3.used 4 < 5 := by
    rw [b3_used_4]; exact ⟨by decide, h, by decide⟩
  rw [if_pos hc]; rfl

private lemma tick_dm0 {extra depth : Nat} (he : 0 < extra) (hd : 1 < depth) :
    tick (cfgDW extra depth) dm0 = dm1 := by
  have hlive : live (cfgDW extra depth) dm0 = true := by
    simp [live, globalRoom, cfgDW, dm0, b0, Meter.bills, he]
  have hdeb : debit (cfgDW extra depth).lim dm0.core.bill (keyPair.state sA.current) =
      some ⟨4, fun j => if j = 1 then b0.used j + 1 else b0.used j, 1⟩ := by
    simpa [cfgDW, dm0, keyPair, sA, idOf_qA] using debit_b0_1 he
  have hall : allowed (cfgDW extra depth) dm0 sA tAB = false := by
    simp [allowed, edgeId, Replay.edge, cfgDW, dm0, keyPair, sA, tAB, ab, make, idOf_qA, idOf_qAB]
  exact tick_skip hlive rfl (by dsimp [cfgDW]; omega) rfl hdeb hall

private lemma tick_dm1 {extra depth : Nat} (he : 0 < extra) (hd : 1 < depth) :
    tick (cfgDW extra depth) dm1 = dm2 := by
  have hlive : live (cfgDW extra depth) dm1 = true := by
    simp [live, globalRoom, cfgDW, dm1, dm0, b0, Meter.bills, he]
  exact tick_pop_empty hlive rfl (by dsimp [cfgDW]; omega) rfl

private lemma tick_dm2 {extra depth : Nat} (he : 0 < extra) (hd : 0 < depth) :
    tick (cfgDW extra depth) dm2 = dm3 := by
  have hlive : live (cfgDW extra depth) dm2 = true := by
    simp [live, globalRoom, cfgDW, dm2, dm0, b0, Meter.bills, he]
  have hdeb : debit (cfgDW extra depth).lim dm2.core.bill (keyPair.state root.current) = some b1 := by
    simpa [cfgDW, dm2, dm0, keyPair, root, idOf_q0] using debit_b0_0 he
  have hall : allowed (cfgDW extra depth) dm2 root tA = false := by
    simp [allowed, edgeId, Replay.edge, cfgDW, dm2, dm0, keyPair, root, tA, a, make, idOf_q0, idOf_qA]
  exact tick_skip hlive rfl (by dsimp [cfgDW]; omega) rfl hdeb hall

private lemma tick_dm3 {extra depth : Nat} (he : 0 < extra) (hd : 0 < depth) :
    tick (cfgDW extra depth) dm3 = dm4 := by
  have hlive : live (cfgDW extra depth) dm3 = true := by
    simp [live, globalRoom, cfgDW, dm3, dm0, b0, Meter.bills, he]
  have hdeb : debit (cfgDW extra depth).lim dm3.core.bill (keyPair.state root.current) = some b1 := by
    simpa [cfgDW, dm3, dm0, keyPair, root, idOf_q0] using debit_b0_0 he
  have hall : allowed (cfgDW extra depth) dm3 root tB = true := by
    simp [allowed, edgeId, Replay.edge, cfgDW, dm3, dm0, keyPair, root, tB, b, make, idOf_q0, idOf_qB]
  have hout : outcome (cfgDW extra depth) root tB = some sB := accept_b
  have hne : active sB.ledger ≠ ∅ := by rw [sB, active_emptyMap]; decide
  rw [tick_push hlive rfl (by dsimp [cfgDW]; omega) rfl hdeb hall hout hne]
  simp [freshFrame, cfgDW, dm3, dm0, dm4, menu_sB, edgeId, Replay.edge, keyPair, root, tB, b, make,
    idOf_q0, idOf_qB, eB]

private lemma tick_dm4 {extra depth : Nat} (he : 1 < extra) (hd : 1 < depth) :
    tick (cfgDW extra depth) dm4 = dm5 := by
  have hlive : live (cfgDW extra depth) dm4 = true := by
    simp [live, globalRoom, cfgDW, dm4, b1, he]
  have hdeb : debit (cfgDW extra depth).lim dm4.core.bill (keyPair.state sB.current) = some b2 := by
    simpa [cfgDW, dm4, keyPair, sB, idOf_qB] using debit_b1_2 he
  have hall : allowed (cfgDW extra depth) dm4 sB tBA = true := by
    simp [allowed, edgeId, Replay.edge, cfgDW, dm4, keyPair, sB, tBA, ba, make, idOf_qB, idOf_qAB]
  have hout : outcome (cfgDW extra depth) sB tBA = some sR := accept_ba
  have hne : active sR.ledger ≠ ∅ := by rw [sR, active_emptyMap]; decide
  rw [tick_push hlive rfl (by dsimp [cfgDW]; omega) rfl hdeb hall hout hne]
  simp [freshFrame, cfgDW, dm4, dm5, menu_sR, edgeId, Replay.edge, keyPair, sB, tBA, ba, make,
    idOf_qB, idOf_qAB, eBA]

private lemma tick_dm5 {extra depth : Nat} (he : 2 < extra) (hd : 2 < depth) :
    tick (cfgDW extra depth) dm5 = dm6 := by
  have hlive : live (cfgDW extra depth) dm5 = true := by
    simp [live, globalRoom, cfgDW, dm5, b2, he]
  have hdeb : debit (cfgDW extra depth).lim dm5.core.bill (keyPair.state sR.current) = some b3 := by
    simpa [cfgDW, dm5, keyPair, sR, idOf_qAB] using debit_b2_3 he
  have hall : allowed (cfgDW extra depth) dm5 sR tC = true := by
    simp [allowed, edgeId, Replay.edge, cfgDW, dm5, keyPair, sR, tC, c, make, idOf_qAB, idOf_qC]
  have hout : outcome (cfgDW extra depth) sR tC = some sC := accept_c_right
  have hne : active sC.ledger ≠ ∅ := by rw [sC, active_emptyMap]; decide
  rw [tick_push hlive rfl (by dsimp [cfgDW]; omega) rfl hdeb hall hout hne]
  simp [freshFrame, cfgDW, dm5, dm6, menu_sC, edgeId, Replay.edge, keyPair, sR, tC, c, make,
    idOf_qAB, idOf_qC, eC]

private lemma tick_dm6 {extra depth : Nat} (he : 3 < extra) (hd : 3 < depth) :
    tick (cfgDW extra depth) dm6 = dm7 := by
  have hlive : live (cfgDW extra depth) dm6 = true := by
    simp [live, globalRoom, cfgDW, dm6, b3, he]
  have hdeb : debit (cfgDW extra depth).lim dm6.core.bill (keyPair.state sC.current) = some b4 := by
    simpa [cfgDW, dm6, keyPair, sC, idOf_qC] using debit_b3_4 he
  have hall : allowed (cfgDW extra depth) dm6 sC tD = true := by
    simp [allowed, edgeId, Replay.edge, cfgDW, dm6, keyPair, sC, tD, d, make, idOf_qC, idOf_qD]
  have hout : outcome (cfgDW extra depth) sC tD = some sD := accept_d
  have hemp : active sD.ledger = ∅ := active_emptyMap ∅ {0,1,2,3,4,5}
  rw [tick_win hlive rfl (by dsimp [cfgDW]; omega) rfl hdeb hall hout hemp]
  simp [cfgDW, dm6, dm7, edgeId, Replay.edge, keyPair, sC, tD, d, make, idOf_qC, idOf_qD, eD]

private lemma iter4_dm0 {extra depth : Nat} (he : 0 < extra) (hd : 1 < depth) :
    iterate (cfgDW extra depth) dm0 4 = dm4 := by
  change tick (cfgDW extra depth) (tick (cfgDW extra depth) (tick (cfgDW extra depth)
    (tick (cfgDW extra depth) dm0))) = dm4
  rw [tick_dm0 he hd, tick_dm1 he hd, tick_dm2 he (by omega), tick_dm3 he (by omega)]

private lemma iter5_dm0 {extra depth : Nat} (he : 1 < extra) (hd : 1 < depth) :
    iterate (cfgDW extra depth) dm0 5 = dm5 := by
  change tick (cfgDW extra depth) (iterate (cfgDW extra depth) dm0 4) = dm5
  rw [iter4_dm0 (by omega) hd, tick_dm4 he hd]

private lemma iter6_dm0 {extra depth : Nat} (he : 2 < extra) (hd : 2 < depth) :
    iterate (cfgDW extra depth) dm0 6 = dm6 := by
  change tick (cfgDW extra depth) (iterate (cfgDW extra depth) dm0 5) = dm6
  rw [iter5_dm0 (by omega) (by omega), tick_dm5 he hd]

private lemma iter7_dm0 {extra depth : Nat} (he : 3 < extra) (hd : 3 < depth) :
    iterate (cfgDW extra depth) dm0 7 = dm7 := by
  change tick (cfgDW extra depth) (iterate (cfgDW extra depth) dm0 6) = dm7
  rw [iter6_dm0 (by omega) (by omega), tick_dm6 he hd]

private lemma run_cfg_decline_ge4 {n : Nat} (hn : 4 ≤ n) :
    run (cfg n) decline = some dm7 := by
  have hcfg : cfg n = cfgDW n 4 := rfl
  rw [run, replay_decline]
  change some (finish (cfgDW n 4) (start (cfgDW n 4) cpDecline)) = some dm7
  rw [start_cfgDW_decline]
  have hpot : 7 ≤ potential (cfgDW n 4) dm0 := by rw [potential_dm0]; omega
  have hdead : live (cfgDW n 4) (iterate (cfgDW n 4) dm0 7) = false := by
    rw [iter7_dm0 (by omega) (by omega)]
    rfl
  rw [finish_eq_of_le hpot hdead, iter7_dm0 (by omega) (by omega)]

/-! ### Goals 7–11 -/

private def rm0 : Machine := { dm0 with seen := [(0,1),(1,3),(3,4)] }
private def rm1 : Machine := { dm1 with seen := [(0,1),(1,3),(3,4)] }
private def rm2 : Machine := { dm2 with seen := [(0,1),(1,3),(3,4)] }
private def rm3 : Machine := { dm3 with seen := [(0,1),(1,3),(3,4)] }
private def rm4 : Machine := { dm4 with seen := [(0,2),(0,1),(1,3),(3,4)] }
private def rm5 : Machine := { dm5 with seen := [(2,3),(0,2),(0,1),(1,3),(3,4)] }
private def rm6 : Machine := { rm5 with todo := [⟨sR, 2, []⟩, ⟨sB, 1, []⟩, ⟨root, 0, []⟩] }
private def rm7 : Machine := { rm5 with todo := [⟨sB, 1, []⟩, ⟨root, 0, []⟩] }
private def rm8 : Machine := { rm5 with todo := [⟨root, 0, []⟩] }
private def rm9 : Machine := { rm5 with todo := [] }

theorem blocked : ∃ m, run (cfg 4) refused = some m ∧ m.winner = none ∧ m.log.length = 2 := by
  have hstart : DFS.start (cfg 4) cpRefused = rm0 := by
    simp [DFS.start, cfg, cpRefused, frames, freshFrame, menu_sA, menu_root, b0, rm0, dm0]
  have hpot : 9 ≤ potential (cfg 4) rm0 := by
    simp [potential, mass, cfg, rm0, dm0, b0, Meter.bills]
  have h01 : tick (cfg 4) rm0 = rm1 := by
    have hl : live (cfg 4) rm0 = true := by simp [live, globalRoom, cfg, rm0, dm0, b0, Meter.bills]
    have hdeb : debit (cfg 4).lim rm0.core.bill (keyPair.state sA.current) =
        some ⟨4, fun j => if j = 1 then b0.used j + 1 else b0.used j, 1⟩ := by
      simpa [cfg, rm0, dm0, keyPair, sA, idOf_qA] using debit_b0_1 (extra := 4) (by omega)
    have hall : allowed (cfg 4) rm0 sA tAB = false := by
      simp [allowed, edgeId, Replay.edge, cfg, rm0, dm0, keyPair, sA, tAB, ab, make, idOf_qA, idOf_qAB]
    exact tick_skip hl rfl (by decide) rfl hdeb hall
  have h12 : tick (cfg 4) rm1 = rm2 := by
    have hl : live (cfg 4) rm1 = true := by simp [live, globalRoom, cfg, rm1, dm1, dm0, b0, Meter.bills]
    exact tick_pop_empty hl rfl (by decide) rfl
  have h23 : tick (cfg 4) rm2 = rm3 := by
    have hl : live (cfg 4) rm2 = true := by simp [live, globalRoom, cfg, rm2, dm2, dm0, b0, Meter.bills]
    have hdeb : debit (cfg 4).lim rm2.core.bill (keyPair.state root.current) = some b1 := by
      simpa [cfg, rm2, dm2, dm0, keyPair, root, idOf_q0] using debit_b0_0 (extra := 4) (by omega)
    have hall : allowed (cfg 4) rm2 root tA = false := by
      simp [allowed, edgeId, Replay.edge, cfg, rm2, dm2, dm0, keyPair, root, tA, a, make, idOf_q0, idOf_qA]
    exact tick_skip hl rfl (by decide) rfl hdeb hall
  have h34 : tick (cfg 4) rm3 = rm4 := by
    have hl : live (cfg 4) rm3 = true := by simp [live, globalRoom, cfg, rm3, dm3, dm0, b0, Meter.bills]
    have hdeb : debit (cfg 4).lim rm3.core.bill (keyPair.state root.current) = some b1 := by
      simpa [cfg, rm3, dm3, dm0, keyPair, root, idOf_q0] using debit_b0_0 (extra := 4) (by omega)
    have hall : allowed (cfg 4) rm3 root tB = true := by
      simp [allowed, edgeId, Replay.edge, cfg, rm3, dm3, dm0, keyPair, root, tB, b, make, idOf_q0, idOf_qB]
    have hne : active sB.ledger ≠ ∅ := by rw [sB, active_emptyMap]; decide
    rw [tick_push hl rfl (by decide) rfl hdeb hall accept_b hne]
    simp [freshFrame, cfg, rm3, dm3, dm0, rm4, dm4, menu_sB, edgeId, Replay.edge, keyPair, root,
      tB, b, make, idOf_q0, idOf_qB, eB]
  have h45 : tick (cfg 4) rm4 = rm5 := by
    have hl : live (cfg 4) rm4 = true := by simp [live, globalRoom, cfg, rm4, dm4, b1]
    have hdeb : debit (cfg 4).lim rm4.core.bill (keyPair.state sB.current) = some b2 := by
      simpa [cfg, rm4, dm4, keyPair, sB, idOf_qB] using debit_b1_2 (extra := 4) (by omega)
    have hall : allowed (cfg 4) rm4 sB tBA = true := by
      simp [allowed, edgeId, Replay.edge, cfg, rm4, dm4, keyPair, sB, tBA, ba, make, idOf_qB, idOf_qAB]
    have hne : active sR.ledger ≠ ∅ := by rw [sR, active_emptyMap]; decide
    rw [tick_push hl rfl (by decide) rfl hdeb hall accept_ba hne]
    simp [freshFrame, cfg, rm4, dm4, rm5, dm5, menu_sR, edgeId, Replay.edge, keyPair, sB,
      tBA, ba, make, idOf_qB, idOf_qAB, eBA]
  have h56 : tick (cfg 4) rm5 = rm6 := by
    have hl : live (cfg 4) rm5 = true := by simp [live, globalRoom, cfg, rm5, dm5, b2]
    have hdeb : debit (cfg 4).lim rm5.core.bill (keyPair.state sR.current) = some b3 := by
      simpa [cfg, rm5, dm5, keyPair, sR, idOf_qAB] using debit_b2_3 (extra := 4) (by omega)
    have hall : allowed (cfg 4) rm5 sR tC = false := by
      simp [allowed, edgeId, Replay.edge, cfg, rm5, dm5, keyPair, sR, tC, c, make, idOf_qAB, idOf_qC]
    exact tick_skip hl rfl (by decide) rfl hdeb hall
  have h67 : tick (cfg 4) rm6 = rm7 := by
    have hl : live (cfg 4) rm6 = true := by simp [live, globalRoom, cfg, rm6, rm5, dm5, b2]
    exact tick_pop_empty hl rfl (by decide) rfl
  have h78 : tick (cfg 4) rm7 = rm8 := by
    have hl : live (cfg 4) rm7 = true := by simp [live, globalRoom, cfg, rm7, rm5, dm5, b2]
    exact tick_pop_empty hl rfl (by decide) rfl
  have h89 : tick (cfg 4) rm8 = rm9 := by
    have hl : live (cfg 4) rm8 = true := by simp [live, globalRoom, cfg, rm8, rm5, dm5, b2]
    exact tick_pop_empty hl rfl (by decide) rfl
  have hiter : iterate (cfg 4) rm0 9 = rm9 := by
    simp only [iterate, h01, h12, h23, h34, h45, h56, h67, h78, h89]
  have hdead : live (cfg 4) (iterate (cfg 4) rm0 9) = false := by
    rw [hiter]; rfl
  refine ⟨rm9, ?_, rfl, rfl⟩
  rw [run, replay_refused]
  change some (finish (cfg 4) (start (cfg 4) cpRefused)) = some rm9
  rw [hstart, finish_eq_of_le hpot hdead, hiter]

theorem recovered : ∃ m t, run (cfg 4) decline = some m ∧ m.winner = some t ∧
    t.current = qD ∧ m.core.bill.spent = 7 ∧ m.core.bill.trials = 4 ∧
    m.core.bill.used (idOf qAB) = 2 ∧ Model.CleanReceipt world root t := by
  refine ⟨dm7, sD, run_cfg_decline_ge4 (le_refl 4), rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [idOf_qAB]; exact b4_used_3
  · refine ⟨active_emptyMap ∅ {0,1,2,3,4,5}, rfl, output_sD, rcptD, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩

theorem exactBudget : ∀ n, publishedSQL (run (cfg n) decline) = some qD ↔ 4 ≤ n := by
  intro n
  constructor
  · intro h
    by_contra hlt
    have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hn with rfl | rfl | rfl | rfl
    · have hrun : run (cfg 0) decline = some dm0 := by
        rw [run, replay_decline]
        change some (finish (cfgDW 0 4) (start (cfgDW 0 4) cpDecline)) = some dm0
        rw [start_cfgDW_decline]
        have hpot : 0 ≤ potential (cfgDW 0 4) dm0 := Nat.zero_le _
        have hdead : live (cfgDW 0 4) (iterate (cfgDW 0 4) dm0 0) = false := by
          simp [iterate, live, globalRoom, cfgDW, dm0, b0, Meter.bills]
        rw [finish_eq_of_le hpot hdead]; rfl
      simp [publishedSQL, hrun, dm0] at h
    · have hrun : run (cfg 1) decline = some dm4 := by
        rw [run, replay_decline]
        change some (DFS.finish (cfgDW 1 4) (DFS.start (cfgDW 1 4) cpDecline)) = some dm4
        rw [start_cfgDW_decline]
        have hpot : 4 ≤ potential (cfgDW 1 4) dm0 := by rw [potential_dm0]; omega
        have hdead : live (cfgDW 1 4) (iterate (cfgDW 1 4) dm0 4) = false := by
          rw [iter4_dm0 (by omega) (by omega)]
          simp [live, globalRoom, cfgDW, dm4, b1]
        rw [finish_eq_of_le hpot hdead, iter4_dm0 (by omega) (by omega)]
      simp [publishedSQL, hrun, dm4] at h
    · have hrun : run (cfg 2) decline = some dm5 := by
        rw [run, replay_decline]
        change some (DFS.finish (cfgDW 2 4) (DFS.start (cfgDW 2 4) cpDecline)) = some dm5
        rw [start_cfgDW_decline]
        have hpot : 5 ≤ potential (cfgDW 2 4) dm0 := by rw [potential_dm0]; omega
        have hdead : live (cfgDW 2 4) (iterate (cfgDW 2 4) dm0 5) = false := by
          rw [iter5_dm0 (by omega) (by omega)]
          simp [live, globalRoom, cfgDW, dm5, b2]
        rw [finish_eq_of_le hpot hdead, iter5_dm0 (by omega) (by omega)]
      simp [publishedSQL, hrun, dm5] at h
    · have hrun : run (cfg 3) decline = some dm6 := by
        rw [run, replay_decline]
        change some (DFS.finish (cfgDW 3 4) (DFS.start (cfgDW 3 4) cpDecline)) = some dm6
        rw [start_cfgDW_decline]
        have hpot : 6 ≤ potential (cfgDW 3 4) dm0 := by rw [potential_dm0]; omega
        have hdead : live (cfgDW 3 4) (iterate (cfgDW 3 4) dm0 6) = false := by
          rw [iter6_dm0 (by omega) (by omega)]
          simp [live, globalRoom, cfgDW, dm6, b3]
        rw [finish_eq_of_le hpot hdead, iter6_dm0 (by omega) (by omega)]
      simp [publishedSQL, hrun, dm6] at h
  · intro hn
    rw [publishedSQL, run_cfg_decline_ge4 hn]
    rfl

theorem singleWidth : publishedSQL (run {cfg 8 with width := 1} decline) = none := by
  let g : Config := {cfg 8 with width := 1}
  let w0 : Machine := ⟨⟨[sA, root], b0⟩, [⟨sA, 1, [tAB]⟩, ⟨root, 0, [tA]⟩], [(0,1),(1,3)], [], none, false⟩
  let w1 : Machine := { w0 with todo := [⟨sA, 1, []⟩, ⟨root, 0, [tA]⟩] }
  let w2 : Machine := { w0 with todo := [⟨root, 0, [tA]⟩] }
  let w3 : Machine := { w0 with todo := [⟨root, 0, []⟩] }
  let w4 : Machine := { w0 with todo := [] }
  have hstart : DFS.start g cpDecline = w0 := by
    simp [DFS.start, g, cfg, cpDecline, frames, freshFrame, menu_sA, menu_root, b0, w0]
  have hpot : 4 ≤ potential g w0 := by
    simp [potential, mass, g, cfg, w0, b0, Meter.bills]
  have h01 : tick g w0 = w1 := by
    have hl : live g w0 = true := by simp [live, globalRoom, g, cfg, w0, b0, Meter.bills]
    have hdeb : debit g.lim w0.core.bill (keyPair.state sA.current) =
        some ⟨4, fun j => if j = 1 then b0.used j + 1 else b0.used j, 1⟩ := by
      simpa [g, cfg, w0, keyPair, sA, idOf_qA] using debit_b0_1 (extra := 8) (by omega)
    have hall : allowed g w0 sA tAB = false := by
      simp [allowed, edgeId, Replay.edge, g, cfg, w0, keyPair, sA, tAB, ab, make, idOf_qA, idOf_qAB]
    exact tick_skip hl rfl (by decide) rfl hdeb hall
  have h12 : tick g w1 = w2 := by
    have hl : live g w1 = true := by simp [live, globalRoom, g, cfg, w1, w0, b0, Meter.bills]
    exact tick_pop_empty hl rfl (by decide) rfl
  have h23 : tick g w2 = w3 := by
    have hl : live g w2 = true := by simp [live, globalRoom, g, cfg, w2, w0, b0, Meter.bills]
    have hdeb : debit g.lim w2.core.bill (keyPair.state root.current) = some b1 := by
      simpa [g, cfg, w2, w0, keyPair, root, idOf_q0] using debit_b0_0 (extra := 8) (by omega)
    have hall : allowed g w2 root tA = false := by
      simp [allowed, edgeId, Replay.edge, g, cfg, w2, w0, keyPair, root, tA, a, make, idOf_q0, idOf_qA]
    exact tick_skip hl rfl (by decide) rfl hdeb hall
  have h34 : tick g w3 = w4 := by
    have hl : live g w3 = true := by simp [live, globalRoom, g, cfg, w3, w0, b0, Meter.bills]
    exact tick_pop_empty hl rfl (by decide) rfl
  have hiter : iterate g w0 4 = w4 := by
    simp only [iterate, h01, h12, h23, h34]
  have hdead : live g (iterate g w0 4) = false := by
    rw [hiter]; rfl
  have hrun : run g decline = some w4 := by
    rw [run, replay_decline]
    change some (finish g (start g cpDecline)) = some w4
    rw [hstart, finish_eq_of_le hpot hdead, hiter]
  change publishedSQL (run g decline) = none
  rw [publishedSQL, hrun]
  rfl

theorem depthCut : publishedSQL (run {cfg 8 with depth := 3} decline) = none := by
  let g : Config := cfgDW 8 3
  let d7 : Machine := { dm6 with todo := [⟨sR, 2, []⟩, ⟨sB, 1, []⟩, ⟨root, 0, []⟩] }
  let d8 : Machine := { dm6 with todo := [⟨sB, 1, []⟩, ⟨root, 0, []⟩] }
  let d9 : Machine := { dm6 with todo := [⟨root, 0, []⟩] }
  let d10 : Machine := { dm6 with todo := [] }
  have hpot : 10 ≤ potential g dm0 := by rw [potential_dm0]; omega
  have h67 : tick g dm6 = d7 := by
    have hl : live g dm6 = true := by simp [live, globalRoom, g, cfgDW, dm6, b3]
    exact tick_pop_depth hl rfl (by decide)
  have h78 : tick g d7 = d8 := by
    have hl : live g d7 = true := by simp [live, globalRoom, g, cfgDW, d7, dm6, b3]
    exact tick_pop_empty hl rfl (by decide) rfl
  have h89 : tick g d8 = d9 := by
    have hl : live g d8 = true := by simp [live, globalRoom, g, cfgDW, d8, dm6, b3]
    exact tick_pop_empty hl rfl (by decide) rfl
  have h910 : tick g d9 = d10 := by
    have hl : live g d9 = true := by simp [live, globalRoom, g, cfgDW, d9, dm6, b3]
    exact tick_pop_empty hl rfl (by decide) rfl
  have hiter : iterate g dm0 10 = d10 := by
    have h6 : iterate g dm0 6 = dm6 := iter6_dm0 (by omega) (by omega)
    change tick g (tick g (tick g (tick g (iterate g dm0 6)))) = d10
    rw [h6, h67, h78, h89, h910]
  have hdead : live g (iterate g dm0 10) = false := by
    rw [hiter]; rfl
  have hrun : run g decline = some d10 := by
    rw [run, replay_decline]
    change some (finish g (start g cpDecline)) = some d10
    rw [start_cfgDW_decline, finish_eq_of_le hpot hdead, hiter]
  change publishedSQL (run g decline) = none
  rw [publishedSQL, hrun]
  rfl

/-! ### Goal 12: locks -/

private def mStraight : Map :=
  fun y => if y = 8 then some 2 else if y = 2 then some 2 else
    if y = 7 then some 1 else if y = 1 then some 1 else emptyMap y

private def mSwapped : Map :=
  fun y => if y = 7 then some 2 else if y = 2 then some 2 else
    if y = 8 then some 1 else if y = 1 then some 1 else emptyMap y

private def xSnap : Snapshot := ⟨{7,8}, mStraight, {3,4}⟩
private def ySnap : Snapshot := ⟨{7,8}, mSwapped, {3,4}⟩

private lemma straight_eq : straight = some xSnap := by
  have hst : stage rawRoot {7,8} rawRoot.names [(1,7),(2,8)] = some mStraight := by
    simp [stage, rawRoot, key, emptyMap, lock]
    rfl
  have hpr : prepare rawRoot {7,8} [(1,7),(2,8)] = some mStraight := by
    unfold prepare
    rw [hst]
    have hc : ∀ z ∈ rawRoot.raw, key mStraight z = key rawRoot.names z := by decide
    change (if ∀ z ∈ rawRoot.raw, key mStraight z = key rawRoot.names z then some mStraight else none) = _
    rw [if_pos hc]
  unfold straight commit
  rw [hpr]
  have hk : keys mStraight {7,8} = {1,2} := by decide
  have ha : active rawRoot = {1,2,3,4} := by rw [rawRoot, active_emptyMap]
  have hc : ({1,2} : Finset Nat).card < ({1,2,3,4} : Finset Nat).card ∧
      Disjoint ({1,2} : Finset Nat) rawRoot.history := by decide
  have hh : rawRoot.history ∪ ({1,2,3,4} \ {1,2}) = {3,4} := by decide
  change (if (keys mStraight {7,8}).card < (active rawRoot).card ∧
      Disjoint (keys mStraight {7,8}) rawRoot.history then
      some (Snapshot.mk {7,8} mStraight (rawRoot.history ∪ (active rawRoot \ keys mStraight {7,8}))) else none) = _
  rw [hk, ha, if_pos hc, hh]; rfl

private lemma swapped_eq : swapped = some ySnap := by
  have hst : stage rawRoot {7,8} rawRoot.names [(1,8),(2,7)] = some mSwapped := by
    simp [stage, rawRoot, key, emptyMap, lock]
    rfl
  have hpr : prepare rawRoot {7,8} [(1,8),(2,7)] = some mSwapped := by
    unfold prepare
    rw [hst]
    have hc : ∀ z ∈ rawRoot.raw, key mSwapped z = key rawRoot.names z := by decide
    change (if ∀ z ∈ rawRoot.raw, key mSwapped z = key rawRoot.names z then some mSwapped else none) = _
    rw [if_pos hc]
  unfold swapped commit
  rw [hpr]
  have hk : keys mSwapped {7,8} = {1,2} := by decide
  have ha : active rawRoot = {1,2,3,4} := by rw [rawRoot, active_emptyMap]
  have hc : ({1,2} : Finset Nat).card < ({1,2,3,4} : Finset Nat).card ∧
      Disjoint ({1,2} : Finset Nat) rawRoot.history := by decide
  have hh : rawRoot.history ∪ ({1,2,3,4} \ {1,2}) = {3,4} := by decide
  change (if (keys mSwapped {7,8}).card < (active rawRoot).card ∧
      Disjoint (keys mSwapped {7,8}) rawRoot.history then
      some (Snapshot.mk {7,8} mSwapped (rawRoot.history ∪ (active rawRoot \ keys mSwapped {7,8}))) else none) = _
  rw [hk, ha, if_pos hc, hh]; rfl

theorem locks : ∃ x y, straight = some x ∧ swapped = some y ∧ x.raw = y.raw ∧
    active x = active y ∧ x.history = y.history ∧ x.names ≠ y.names ∧
    (commit x {1} [(7,1)]).isSome ∧ commit y {1} [(7,1)] = none := by
  refine ⟨xSnap, ySnap, straight_eq, swapped_eq, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · have hx : active xSnap = {1,2} := by decide
    have hy : active ySnap = {1,2} := by decide
    rw [hx, hy]
  · intro h
    have h7 := congrFun h 7
    revert h7
    decide
  · have hst : stage xSnap {1} xSnap.names [(7,1)] = some mStraight := by
      simp [stage, xSnap, key, mStraight, lock]
    have hpr : prepare xSnap {1} [(7,1)] = some mStraight := by
      unfold prepare
      rw [hst]
      change (if ∀ z ∈ xSnap.raw, key mStraight z = key mStraight z then some mStraight else none) = _
      simp
    have hcom : commit xSnap {1} [(7,1)] = some ⟨{1}, mStraight, {2,3,4}⟩ := by
      unfold commit
      rw [hpr]
      have hk : keys mStraight {1} = {1} := by decide
      have ha : active xSnap = {1,2} := by decide
      have hc : ({1} : Finset Nat).card < ({1,2} : Finset Nat).card ∧
          Disjoint ({1} : Finset Nat) xSnap.history := by decide
      have hh : xSnap.history ∪ ({1,2} \ {1}) = {2,3,4} := by decide
      change (if (keys mStraight {1}).card < (active xSnap).card ∧
          Disjoint (keys mStraight {1}) xSnap.history then
          some (Snapshot.mk {1} mStraight (xSnap.history ∪ (active xSnap \ keys mStraight {1}))) else none) = _
      rw [hk, ha, if_pos hc, hh]
    rw [hcom]; rfl
  · have hst : stage ySnap {1} ySnap.names [(7,1)] = none := by
      simp [stage, ySnap, key, mSwapped, lock]
    unfold commit prepare
    rw [hst]
    rfl

theorem targets : Goals :=
  ⟨FrontierLab.Diamond.Proof.reachable,
   FrontierLab.Diamond.Proof.history,
   FrontierLab.Diamond.Proof.incomparable,
   FrontierLab.Diamond.Proof.obstruction,
   FrontierLab.Diamond.Proof.unsoundKey,
   FrontierLab.Diamond.Proof.cacheSeparates,
   FrontierLab.Diamond.Proof.blocked,
   FrontierLab.Diamond.Proof.recovered,
   FrontierLab.Diamond.Proof.exactBudget,
   FrontierLab.Diamond.Proof.singleWidth,
   FrontierLab.Diamond.Proof.depthCut,
   FrontierLab.Diamond.Proof.locks⟩

end FrontierLab.Diamond.Proof
