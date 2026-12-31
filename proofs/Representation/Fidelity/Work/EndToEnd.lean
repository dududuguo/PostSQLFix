import Fidelity.EndToEnd
import Fidelity.Work.Machine
import Fidelity.Work.Wire
set_option autoImplicit false
namespace Fidelity.EndToEnd.Proof
open Suite PostSQLFix.Transport FrontierLab Recovery Negative Machine

private lemma path_trans {E : Environment} {a b c : Session}
    (h1 : Recovery.Path E a b) (h2 : Recovery.Path E b c) : Recovery.Path E a c := by
  induction h2 with
  | root => exact h1
  | step _ hacc ih => exact Recovery.Path.step ih hacc

private lemma count_map_inj {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).count (f a) = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : x = a
    · subst h
      simp
    · have hne : f x ≠ f a := fun heq => h (hf heq)
      simp [beq_false_of_ne h, beq_false_of_ne hne]

private lemma readJob_root_dirty {j : Publish.Job} {cp : Replay.Checkpoint}
    (h : Publish.readJob j = some cp) : active j.root.ledger ≠ ∅ := by
  unfold Publish.readJob Publish.restore at h
  simp only [guard, pure, bind, Option.bind_eq_some_iff, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨_, h1, _⟩
  split at h1
  · rename_i hc1
    exact hc1.2
  · cases h1

private lemma certified_readJob {b : Batch} {t : State} (hcert : Certified b t) :
    Publish.readJob {b.job with events := b.prior.map Wire.project} = some b.cp :=
  Fidelity.Wire.Proof.replay b.digest b.root b.job b.prior b.cp hcert.1

private lemma certified_valid_start {b : Batch} {t : State} (hcert : Certified b t) :
    valid (lim b) (start b).bill :=
  (FrontierLab.Publish.Proof.oldCap _ b.cp (certified_readJob hcert)).2.2

private lemma linked_mem_subset {E : Environment} {l : Limits} {s t : State}
    {xs : List Query} {q : Query} (hl : Linked E l s xs t) (hq : q ∈ xs) :
    s.point.visited ⊆ q.ancestors := by
  induction hl with
  | nil _ => cases hq
  | @cons s u t q0 xs hfits htick hrest ih =>
    rcases List.mem_cons.mp hq with rfl | hq'
    · have hv : q.ancestors = s.point.visited := congrArg Fidelity.Path.Cursor.visited hfits
      rw [hv]
      exact List.Subset.refl _
    · have hstep : s.point.visited ⊆ u.point.visited :=
        Fidelity.Machine.Proof.ancestor E l s [q0] u (Linked.cons hfits htick (Linked.nil u))
      exact hstep.trans (ih hq')

theorem origin : ∀ b t, Certified b t → Recovery.Path b.job.env b.job.root t.point.session := by
  intro b t hcert
  have hread := certified_readJob hcert
  have hline : Spine.Line b.job.env b.job.root (Spine.stack b.cp) :=
    (FrontierLab.Publish.Proof.prepared _ b.cp hread).1
  have hp1 : Recovery.Path b.job.env b.job.root b.cp.tip :=
    FrontierLab.Spine.Proof.fromRoot b.job.env b.job.root (Spine.stack b.cp) hline b.cp.tip
      (List.mem_cons_self ..)
  have hp2 : Recovery.Path b.job.env b.cp.tip t.point.session :=
    Fidelity.Machine.Proof.sound b.job.env (lim b) (start b) (requests b) t hcert.2.2.2.2
  exact path_trans hp1 hp2

theorem sameRun : ∀ b t log, Certified b t →
    scan (lim b) (cached b.job.env (build b.job.env log)) (start b) (requests b) = some t := by
  intro b t log hcert
  exact Fidelity.Machine.Proof.cachedReplay b.job.env (lim b) (start b) (requests b) t log
    hcert.2.2.2.2

theorem paid : ∀ b t, Certified b t →
    t.bill.spent = b.prior.length + b.offers.length ∧ t.bill.trials = b.offers.length := by
  intro b t hcert
  have hval := certified_valid_start hcert
  have hfb := Fidelity.Machine.Proof.fixedBudget b.job.env (lim b) (start b) (requests b) t
    hcert.2.2.2.2 hval
  have hch := (Fidelity.Wire.Proof.exactLedger b.digest b.root b.job b.prior b.cp b.codec
    hcert.1 hcert.2.2.1).1
  have hsp0 : (start b).bill.spent = b.prior.length := by
    change b.cp.charges.length + 0 = b.prior.length
    rw [hch]
    simp [Wire.charges]
  have htr0 : (start b).bill.trials = 0 := rfl
  have hreq : (requests b).length = b.offers.length := List.length_map ..
  rw [hsp0, hreq] at hfb
  rw [htr0] at hfb
  exact ⟨hfb.2.1, by omega⟩

theorem perLex : ∀ b t, Certified b t → ∀ k, t.bill.used (b.codec.state k) = (allKeys b).count k := by
  intro b t hcert k
  have hcnt := Fidelity.Machine.Proof.counts b.job.env (lim b) (start b) (requests b) t
    hcert.2.2.2.2 (b.codec.state k)
  have hch := (Fidelity.Wire.Proof.exactLedger b.digest b.root b.job b.prior b.cp b.codec
    hcert.1 hcert.2.2.1).1
  have hstart : (start b).bill.used (b.codec.state k) = (b.prior.map (fun x => x.src.lex)).count k := by
    change b.cp.charges.count (b.codec.state k) + ([] : List Nat).count (b.codec.state k) = _
    rw [hch, List.count_nil, Nat.add_zero]
    have hmap : Wire.charges b.codec b.prior = (b.prior.map (fun x => x.src.lex)).map b.codec.state := by
      unfold Wire.charges
      rw [List.map_map]
      rfl
    rw [hmap]
    exact count_map_inj hcert.2.1.1 (b.prior.map (fun x => x.src.lex)) k
  have hids : ids (requests b) = (b.offers.map (fun x => x.src.lex)).map b.codec.state := by
    unfold ids requests
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro p hp
    exact (hcert.2.2.2.1 p hp).1
  rw [hcnt, hstart, hids, count_map_inj hcert.2.1.1 (b.offers.map (fun x => x.src.lex)) k]
  unfold allKeys
  rw [List.count_append]

theorem cap : ∀ b t, Certified b t → ∀ k, (allKeys b).count k ≤ b.job.policy.perState := by
  intro b t hcert k
  have hval := certified_valid_start hcert
  have hfb := Fidelity.Machine.Proof.fixedBudget b.job.env (lim b) (start b) (requests b) t
    hcert.2.2.2.2 hval
  have hle : t.bill.used (b.codec.state k) ≤ b.job.policy.perState := hfb.1.2.2 (b.codec.state k)
  rw [Fidelity.EndToEnd.Proof.perLex b t hcert k] at hle
  exact hle

theorem total : ∀ b t, Certified b t →
    (allKeys b).length ≤ (lim b).hard ∧ b.offers.length ≤ b.job.policy.extra := by
  intro b t hcert
  have hval := certified_valid_start hcert
  have hfb := Fidelity.Machine.Proof.fixedBudget b.job.env (lim b) (start b) (requests b) t
    hcert.2.2.2.2 hval
  have hpaid := Fidelity.EndToEnd.Proof.paid b t hcert
  have hall : (allKeys b).length = b.prior.length + b.offers.length := by
    simp [allKeys]
  have hhard : t.bill.spent ≤ (lim b).hard := hfb.1.1
  have hextra : t.bill.trials ≤ b.job.policy.extra := hfb.1.2.1
  rw [hpaid.1, ← hall] at hhard
  rw [hpaid.2] at hextra
  exact ⟨hhard, hextra⟩

theorem initialKey : ∀ b t, Certified b t → b.codec.state b.root.lex ∈ t.point.visited := by
  intro b t hcert
  have hsub := Fidelity.Machine.Proof.ancestor b.job.env (lim b) (start b) (requests b) t
    hcert.2.2.2.2
  exact hsub (List.mem_cons_self ..)

theorem visited : ∀ b t, Certified b t → ∀ x ∈ b.prior, x.grant.isSome →
    ∀ y, x.dst = some y → b.codec.state y.lex ∈ t.point.visited := by
  intro b t hcert x hx hgr y hdst
  have hsub := Fidelity.Machine.Proof.ancestor b.job.env (lim b) (start b) (requests b) t
    hcert.2.2.2.2
  apply hsub
  apply List.mem_cons_of_mem
  rw [List.mem_map]
  refine ⟨x, List.mem_filter.mpr ⟨hx, hgr⟩, ?_⟩
  rw [hdst]
  rfl

theorem priorRepeat : ∀ b t, Certified b t → ∀ p ∈ b.offers,
    b.codec.state p.dst.lex ∈ (start b).point.visited → decideStep b.job.env p.query = none := by
  intro b t hcert p hp hmem
  have hsub : (start b).point.visited ⊆ p.query.ancestors :=
    linked_mem_subset hcert.2.2.2.2 (List.mem_map_of_mem hp)
  have hdst : p.query.dst = b.codec.state p.dst.lex := (hcert.2.2.2.1 p hp).2.1
  have hanc : p.query.dst ∈ p.query.ancestors := hdst ▸ hsub hmem
  have hfresh : Fidelity.Path.fresh p.query.ancestors (input p.query) = false := by
    cases hf : Fidelity.Path.fresh p.query.ancestors (input p.query) with
    | false => rfl
    | true => exact absurd hanc ((Fidelity.Path.Proof.exact p.query.ancestors (input p.query)).mp hf).2
  unfold decideStep Fidelity.Path.step cursor
  rw [hfresh]
  rfl

theorem committed : ∀ b t, Certified b t → ∀ p ∈ b.offers, ∀ u,
    decideStep b.job.env p.query = some u → u.session.current = p.dst.tree ∧ p.src.lex ≠ p.dst.lex := by
  intro b t hcert p hp u hstep
  have henc := hcert.2.2.2.1 p hp
  unfold decideStep Fidelity.Path.step at hstep
  cases hf : Fidelity.Path.fresh (cursor p.query).visited (input p.query) with
  | false =>
    rw [hf] at hstep
    simp [guard] at hstep
  | true =>
    rw [hf] at hstep
    simp only [guard, ↓reduceIte, pure, bind, Option.bind_some] at hstep
    cases ha : Dominance.applyOne b.job.env (cursor p.query).session (input p.query).trial with
    | none =>
      rw [ha] at hstep
      cases hstep
    | some sess =>
      rw [ha] at hstep
      cases hstep
      have hne_id : p.query.src ≠ p.query.dst :=
        ((Fidelity.Path.Proof.exact (cursor p.query).visited (input p.query)).mp hf).1
      have hne_lex : p.src.lex ≠ p.dst.lex := by
        intro heq
        apply hne_id
        rw [henc.1, henc.2.1, heq]
      have hcur : sess.current = p.query.request.proposal.sql :=
        (Suite.Solution.all.integration.sourceIdentity _ _ _ _ _ ha).2.2
      exact ⟨hcur.trans henc.2.2.2.2.2.1, hne_lex⟩

theorem refuseSwap : ∀ b t, Certified b t → ∀ p ∈ b.offers, ∀ q, compatibleKey q p.query →
    q.request.candidateText = p.dst.text ∧ q.request.sourceText = p.src.text := by
  intro b t hcert p hp q hcompat
  have hreq : q.request = p.query.request :=
    ((Fidelity.Negative.Proof.exact q p.query).mp hcompat).1
  have henc := hcert.2.2.2.1 p hp
  rw [hreq]
  exact ⟨henc.2.2.2.1, henc.2.2.1⟩

theorem gate : ∀ b t, Certified b t → synced b.job.env b.job.root →
    synced b.job.env t.point.session ∧ Disjoint (active t.point.session.ledger) b.job.root.ledger.history := by
  intro b t hcert hsync
  have hp := Fidelity.EndToEnd.Proof.origin b t hcert
  exact ⟨Recovery.sync hp hsync, Recovery.noReplay hp hsync⟩

theorem acceptedBound : ∀ b t, Certified b t →
    b.cp.parents.length + t.accepted.length + (active t.point.session.ledger).card ≤
    (active b.job.root.ledger).card := by
  intro b t hcert
  have hread := certified_readJob hcert
  have hline : Spine.Line b.job.env b.job.root (Spine.stack b.cp) :=
    (FrontierLab.Publish.Proof.prepared _ b.cp hread).1
  have hbd := FrontierLab.Spine.Proof.bounded b.job.env b.job.root b.cp.tip b.cp.parents hline
  unfold Spine.height at hbd
  have hdesc := Fidelity.Machine.Proof.descent b.job.env (lim b) (start b) (requests b) t
    hcert.2.2.2.2
  change t.accepted.length + (active t.point.session.ledger).card ≤
    ([] : List Session).length + (active b.cp.tip.ledger).card at hdesc
  simp only [List.length_nil, Nat.zero_add] at hdesc
  omega

private lemma cleanReceipt_of_path {E : Environment} {root sess : Session}
    (hp : Recovery.Path E root sess) (hdirty : active root.ledger ≠ ∅)
    (hclean : active sess.ledger = ∅) : Model.CleanReceipt E root sess := by
  cases hp with
  | root =>
    exact absurd hclean hdirty
  | step p hacc =>
    rcases Recovery.published p hacc hclean with
      ⟨proof, _, htick, horig, hsql, hexec, hsnap, hres, hout⟩
    exact ⟨hclean, Recovery.origin (Recovery.Path.step p hacc), hout,
      proof, htick, horig, hsql, hexec, hsnap, hres⟩

theorem ticket : ∀ b t, Certified b t → active t.point.session.ledger = ∅ →
    Model.CleanReceipt b.job.env b.job.root t.point.session := by
  intro b t hcert hclean
  have hdirty := readJob_root_dirty (certified_readJob hcert)
  exact cleanReceipt_of_path (Fidelity.EndToEnd.Proof.origin b t hcert) hdirty hclean

/-! ### Witness construction on Diamond's right branch -/

private lemma w_keys_emptyMap (w : Finset Nat) : keys emptyMap w = w := by
  ext x
  simp [keys, key, emptyMap]

private lemma w_active_emptyMap (r h : Finset Nat) : active ⟨r, emptyMap, h⟩ = r :=
  w_keys_emptyMap r

private lemma w_prepare_emptyMap_nil (r h w : Finset Nat) :
    prepare ⟨r, emptyMap, h⟩ w [] = some emptyMap := by
  simp [prepare, stage]

private lemma w_commit_emptyMap_nil (r h w : Finset Nat) :
    commit ⟨r, emptyMap, h⟩ w [] =
      if w.card < r.card ∧ Disjoint w h then some ⟨w, emptyMap, h ∪ (r \ w)⟩ else none := by
  simp [commit, w_prepare_emptyMap_nil, w_keys_emptyMap, w_active_emptyMap]

private lemma w_stagePlan_emptyMap {s : Session} {o : Offer} {a b : Analysis} {ev : Evidence}
    {r h w : Finset Nat}
    (hs : s.ledger = ⟨r, emptyMap, h⟩)
    (hsrc : o.source = s.current)
    (ha : Diamond.world.analyze s.current = some a)
    (hrawA : raw a = r)
    (hb : Diamond.world.analyze o.sql = some b)
    (hrawB : raw b = w)
    (hev : Diamond.world.compile s.current o.sql = some ev)
    (htrans : ev.transport = [])
    (hstr : structural Diamond.world s.current o.sql a b ev o.script = true) :
    stagePlan Diamond.world s o =
      if w.card < r.card ∧ Disjoint w h then some ⟨w, emptyMap, h ∪ (r \ w)⟩ else none := by
  unfold stagePlan
  simp [hs, hsrc, ha, hrawA, hb, hrawB, hev, htrans, hstr, w_commit_emptyMap_nil]

private lemma w_accept_dirty {s : Session} {o : Offer} {r : Option ProofOfRun} {u : Snapshot}
    (hsp : stagePlan Diamond.world s o = some u) (hne : active u ≠ ∅) :
    accept Diamond.world s o r = some ⟨s.initial, o.sql, u, none⟩ := by
  unfold accept
  rw [hsp]
  change (if active u = ∅ then _ else some (Session.mk s.initial o.sql u none)) = _
  rw [if_neg hne]

private lemma w_accept_clean {s : Session} {o : Offer} {a : ProofOfRun} {u : Snapshot}
    (hsp : stagePlan Diamond.world s o = some u) (hemp : active u = ∅)
    (hu : usable Diamond.world s.initial o.sql a = true) :
    accept Diamond.world s o (some a) = some ⟨s.initial, o.sql, u, some a⟩ := by
  unfold accept
  rw [hsp]
  change (if active u = ∅ then if usable Diamond.world s.initial o.sql a = true
    then some (Session.mk s.initial o.sql u (some a)) else none else _) = _
  rw [if_pos hemp, if_pos hu]

private def wRcptD : ProofOfRun := ⟨11, 7, Diamond.q0, Diamond.qD, .rows⟩
private def wSB : Session := ⟨Diamond.q0, Diamond.qB, ⟨{0,1,5}, emptyMap, {2,3}⟩, none⟩
private def wSR : Session := ⟨Diamond.q0, Diamond.qAB, ⟨{0,1}, emptyMap, {2,3,5}⟩, none⟩
private def wSC : Session := ⟨Diamond.q0, Diamond.qC, ⟨{4}, emptyMap, {0,1,2,3,5}⟩, none⟩
private def wSD : Session := ⟨Diamond.q0, Diamond.qD, ⟨∅, emptyMap, {0,1,2,3,4,5}⟩, some wRcptD⟩

private lemma w_analyze_q0 : Diamond.world.analyze Diamond.q0 = Diamond.facts [0,1,2,3] [Diamond.addrA,Diamond.addrB] := by decide
private lemma w_analyze_qB : Diamond.world.analyze Diamond.qB = Diamond.facts [0,1,5] [Diamond.addrA] := by decide
private lemma w_analyze_qAB : Diamond.world.analyze Diamond.qAB = Diamond.facts [0,1] [Diamond.addrC] := by decide
private lemma w_analyze_qC : Diamond.world.analyze Diamond.qC = Diamond.facts [4] [Diamond.addrD] := by decide
private lemma w_analyze_qD : Diamond.world.analyze Diamond.qD = Diamond.facts [] [] := by decide

private lemma w_compile_q0_qB : Diamond.world.compile Diamond.q0 Diamond.qB = some ⟨[Diamond.packet],[]⟩ := by decide
private lemma w_compile_qB_qAB : Diamond.world.compile Diamond.qB Diamond.qAB = some ⟨[Diamond.packet],[]⟩ := by decide
private lemma w_compile_qAB_qC : Diamond.world.compile Diamond.qAB Diamond.qC = some ⟨[Diamond.packet],[]⟩ := by decide
private lemma w_compile_qC_qD : Diamond.world.compile Diamond.qC Diamond.qD = some ⟨[Diamond.packet],[]⟩ := by decide

private lemma w_raw_q0 : raw ⟨[0,1,2,3].map Diamond.occ, [Diamond.addrA,Diamond.addrB].map Diamond.op⟩ = {0,1,2,3} := by decide
private lemma w_raw_qB : raw ⟨[0,1,5].map Diamond.occ, [Diamond.addrA].map Diamond.op⟩ = {0,1,5} := by decide
private lemma w_raw_qAB : raw ⟨[0,1].map Diamond.occ, [Diamond.addrC].map Diamond.op⟩ = {0,1} := by decide
private lemma w_raw_qC : raw ⟨[4].map Diamond.occ, [Diamond.addrD].map Diamond.op⟩ = {4} := by decide
private lemma w_raw_qD : raw ⟨[].map Diamond.occ, [].map Diamond.op⟩ = ∅ := by decide

private lemma w_struct_b :
    structural Diamond.world Diamond.q0 Diamond.qB
      ⟨[0,1,2,3].map Diamond.occ, [Diamond.addrA,Diamond.addrB].map Diamond.op⟩
      ⟨[0,1,5].map Diamond.occ, [Diamond.addrA].map Diamond.op⟩
      ⟨[Diamond.packet],[]⟩ Diamond.b.offer.script = true := by decide

private lemma w_struct_ba :
    structural Diamond.world Diamond.qB Diamond.qAB
      ⟨[0,1,5].map Diamond.occ, [Diamond.addrA].map Diamond.op⟩
      ⟨[0,1].map Diamond.occ, [Diamond.addrC].map Diamond.op⟩
      ⟨[Diamond.packet],[]⟩ Diamond.ba.offer.script = true := by decide

private lemma w_struct_c :
    structural Diamond.world Diamond.qAB Diamond.qC
      ⟨[0,1].map Diamond.occ, [Diamond.addrC].map Diamond.op⟩
      ⟨[4].map Diamond.occ, [Diamond.addrD].map Diamond.op⟩
      ⟨[Diamond.packet],[]⟩ Diamond.c.offer.script = true := by decide

private lemma w_struct_d :
    structural Diamond.world Diamond.qC Diamond.qD
      ⟨[4].map Diamond.occ, [Diamond.addrD].map Diamond.op⟩
      ⟨[].map Diamond.occ, [].map Diamond.op⟩
      ⟨[Diamond.packet],[]⟩ Diamond.d.offer.script = true := by decide

private lemma w_accept_b :
    accept Diamond.world Diamond.root Diamond.b.offer Diamond.b.proofOfRun = some wSB := by
  have hsp : stagePlan Diamond.world Diamond.root Diamond.b.offer = some wSB.ledger := by
    rw [w_stagePlan_emptyMap (s := Diamond.root) (o := Diamond.b.offer) rfl rfl
      w_analyze_q0 w_raw_q0 w_analyze_qB w_raw_qB w_compile_q0_qB rfl w_struct_b]
    have hc : ({0,1,5} : Finset Nat).card < ({0,1,2,3} : Finset Nat).card ∧
        Disjoint ({0,1,5} : Finset Nat) ∅ := by decide
    have hh : (∅ : Finset Nat) ∪ ({0,1,2,3} \ {0,1,5}) = {2,3} := by decide
    rw [if_pos hc, hh]; rfl
  have hne : active wSB.ledger ≠ ∅ := by rw [wSB, w_active_emptyMap]; decide
  exact w_accept_dirty hsp hne

private lemma w_accept_ba :
    accept Diamond.world wSB Diamond.ba.offer Diamond.ba.proofOfRun = some wSR := by
  have hsp : stagePlan Diamond.world wSB Diamond.ba.offer = some wSR.ledger := by
    rw [w_stagePlan_emptyMap (s := wSB) (o := Diamond.ba.offer) rfl rfl
      w_analyze_qB w_raw_qB w_analyze_qAB w_raw_qAB w_compile_qB_qAB rfl w_struct_ba]
    have hc : ({0,1} : Finset Nat).card < ({0,1,5} : Finset Nat).card ∧
        Disjoint ({0,1} : Finset Nat) {2,3} := by decide
    have hh : ({2,3} : Finset Nat) ∪ ({0,1,5} \ {0,1}) = {2,3,5} := by decide
    rw [if_pos hc, hh]; rfl
  have hne : active wSR.ledger ≠ ∅ := by rw [wSR, w_active_emptyMap]; decide
  exact w_accept_dirty hsp hne

private lemma w_accept_c :
    accept Diamond.world wSR Diamond.c.offer Diamond.c.proofOfRun = some wSC := by
  have hsp : stagePlan Diamond.world wSR Diamond.c.offer = some wSC.ledger := by
    rw [w_stagePlan_emptyMap (s := wSR) (o := Diamond.c.offer) rfl rfl
      w_analyze_qAB w_raw_qAB w_analyze_qC w_raw_qC w_compile_qAB_qC rfl w_struct_c]
    have hc : ({4} : Finset Nat).card < ({0,1} : Finset Nat).card ∧
        Disjoint ({4} : Finset Nat) {2,3,5} := by decide
    have hh : ({2,3,5} : Finset Nat) ∪ ({0,1} \ {4}) = {0,1,2,3,5} := by decide
    rw [if_pos hc, hh]; rfl
  have hne : active wSC.ledger ≠ ∅ := by rw [wSC, w_active_emptyMap]; decide
  exact w_accept_dirty hsp hne

private lemma w_accept_d :
    accept Diamond.world wSC Diamond.d.offer Diamond.d.proofOfRun = some wSD := by
  have hsp : stagePlan Diamond.world wSC Diamond.d.offer = some wSD.ledger := by
    rw [w_stagePlan_emptyMap (s := wSC) (o := Diamond.d.offer) rfl rfl
      w_analyze_qC w_raw_qC w_analyze_qD w_raw_qD w_compile_qC_qD rfl w_struct_d]
    have hc : (∅ : Finset Nat).card < ({4} : Finset Nat).card ∧
        Disjoint (∅ : Finset Nat) {0,1,2,3,5} := by decide
    have hh : ({0,1,2,3,5} : Finset Nat) ∪ ({4} \ ∅) = {0,1,2,3,4,5} := by decide
    rw [if_pos hc, hh]; rfl
  have hemp : active wSD.ledger = ∅ := by rw [wSD, w_active_emptyMap]
  have hr : Diamond.d.proofOfRun = some wRcptD := by decide
  have hu : usable Diamond.world Diamond.q0 Diamond.qD wRcptD = true := by decide
  rw [hr]
  exact w_accept_clean hsp hemp hu

private def wSql0  : Keys.SQL := ⟨"q0",  .fallback "q0",  Diamond.q0,  .parsed Diamond.q0⟩
private def wSqlB  : Keys.SQL := ⟨"qB",  .fallback "qB",  Diamond.qB,  .parsed Diamond.qB⟩
private def wSqlAB : Keys.SQL := ⟨"qAB", .fallback "qAB", Diamond.qAB, .parsed Diamond.qAB⟩
private def wSqlC  : Keys.SQL := ⟨"qC",  .fallback "qC",  Diamond.qC,  .parsed Diamond.qC⟩
private def wSqlD  : Keys.SQL := ⟨"qD",  .fallback "qD",  Diamond.qD,  .parsed Diamond.qD⟩

private def wRowB : Wire.Row := ⟨wSql0, some wSqlB, some "q0", 1, 0, some Diamond.b⟩

private def wDataB : Ledger.Data := ⟨Diamond.q0, Diamond.qB, none, [0, 1, 5], [], [2, 3]⟩
private def wDataR : Ledger.Data := ⟨Diamond.q0, Diamond.qAB, none, [0, 1], [], [2, 3, 5]⟩
private def wDataC : Ledger.Data := ⟨Diamond.q0, Diamond.qC, none, [4], [], [0, 1, 2, 3, 5]⟩

private lemma w_read_nil : Ledger.read [] = emptyMap := by
  funext _
  rfl

private lemma w_view_B : Ledger.view wDataB = wSB := by
  unfold Ledger.view wDataB wSB
  have h1 : ([0, 1, 5] : List Nat).toFinset = {0, 1, 5} := by decide
  have h2 : ([2, 3] : List Nat).toFinset = {2, 3} := by decide
  rw [h1, h2, w_read_nil]

private lemma w_view_R : Ledger.view wDataR = wSR := by
  unfold Ledger.view wDataR wSR
  have h1 : ([0, 1] : List Nat).toFinset = {0, 1} := by decide
  have h2 : ([2, 3, 5] : List Nat).toFinset = {2, 3, 5} := by decide
  rw [h1, h2, w_read_nil]

private lemma w_view_C : Ledger.view wDataC = wSC := by
  unfold Ledger.view wDataC wSC
  have h1 : ([4] : List Nat).toFinset = {4} := by decide
  have h2 : ([0, 1, 2, 3, 5] : List Nat).toFinset = {0, 1, 2, 3, 5} := by decide
  rw [h1, h2, w_read_nil]

private lemma w_corpus_factors : Keys.Factors (Wire.corpus [wRowB]) := by
  intro s hs t ht htree
  have hq : Diamond.q0 ≠ Diamond.qB := by decide
  simp only [Wire.corpus, wRowB, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Option.toList_some, List.mem_cons, List.not_mem_nil, or_false] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact absurd htree hq
  · exact absurd htree.symm hq
  · exact ⟨rfl, rfl⟩

theorem witness : ∀ c : Keys.Codec, Keys.Faithful c → ∃ b t, b.codec = c ∧ Certified b t ∧
    b.job.env = Diamond.world ∧ b.job.root = Diamond.root ∧ b.prior.length = 1 ∧
    b.offers.length = 3 ∧ t.accepted.length = 3 ∧ t.point.session.current = Diamond.qD ∧
    active t.point.session.ledger = ∅ := by
  intro c hc
  let k0 := c.state wSql0.lex
  let kB := c.state wSqlB.lex
  let kAB := c.state wSqlAB.lex
  let kC := c.state wSqlC.lex
  let kD := c.state wSqlD.lex
  let keys : Replay.Keys := Keys.compile c (Wire.corpus [wRowB])
  have hagree : Keys.Agree c keys (Wire.corpus [wRowB]) :=
    Fidelity.Keys.Proof.construct (Wire.corpus [wRowB]) c w_corpus_factors
  have hmem0 : wSql0 ∈ Wire.corpus [wRowB] := by simp [Wire.corpus, wRowB]
  have hmemB : wSqlB ∈ Wire.corpus [wRowB] := by simp [Wire.corpus, wRowB]
  have hk0 : keys.state Diamond.q0 = k0 := (hagree wSql0 hmem0).1
  have heB : keys.edit Diamond.qB = c.edit wSqlB.edit := (hagree wSqlB hmemB).2
  let job : Publish.Job :=
    ⟨Diamond.world, keys, ⟨5, 4, 5, none, none⟩, Diamond.root, 2, Diamond.menu,
     ⟨1, 1, 0, 4, Diamond.qB, false, 5⟩, [wRowB].map Wire.project⟩
  let cp : Replay.Checkpoint :=
    ⟨wSB, [Diamond.root], 0, [k0], [(k0, c.edit wSqlB.edit)]⟩
  let v0 : List Nat := [k0, kB]
  let v1 : List Nat := kAB :: kB :: v0
  let v2 : List Nat := kC :: kAB :: v1
  let v3 : List Nat := kD :: kC :: v2
  let qBA : Query := ⟨wDataB, ⟨"qB", "qAB", false, 11, 7, Diamond.ba.offer, Diamond.ba.proofOfRun⟩, v0, kB, kAB⟩
  let qC  : Query := ⟨wDataR, ⟨"qAB", "qC", false, 11, 7, Diamond.c.offer, Diamond.c.proofOfRun⟩, v1, kAB, kC⟩
  let qD  : Query := ⟨wDataC, ⟨"qC", "qD", false, 11, 7, Diamond.d.offer, Diamond.d.proofOfRun⟩, v2, kC, kD⟩
  let propBA : Proposed := ⟨wSqlB, wSqlAB, qBA⟩
  let propC  : Proposed := ⟨wSqlAB, wSqlC, qC⟩
  let propD  : Proposed := ⟨wSqlC, wSqlD, qD⟩
  let b : Batch := ⟨id, wSql0, job, [wRowB], c, cp, [propBA, propC, propD]⟩
  have hcardRoot : (active Diamond.root.ledger).card = 4 := by
    rw [Diamond.root, w_active_emptyMap]; decide
  have hdirtyRoot : active Diamond.root.ledger ≠ ∅ := by
    rw [Diamond.root, w_active_emptyMap]; decide
  have hdirtyB : active wSB.ledger ≠ ∅ := by
    rw [wSB, w_active_emptyMap]; decide
  have hlim : lim b = ⟨5, 20, 5⟩ := by
    unfold lim Publish.cfg Publish.config
    dsimp only [b, job]
    rw [hcardRoot]
    rfl
  have hrep : Replay.replay Diamond.world keys 5 (Replay.seed Diamond.root)
      ([wRowB].map Wire.project) = some cp := by
    change Replay.step Diamond.world keys 5 (Replay.seed Diamond.root) (Wire.project wRowB) = some cp
    unfold Replay.step
    have hg1 : ((Wire.project wRowB).state == (Replay.seed Diamond.root).parents.length &&
        (Wire.project wRowB).number == (Replay.seed Diamond.root).cursor + 1 &&
        (Wire.project wRowB).source == (Replay.seed Diamond.root).tip.current) = true := by decide
    have hg2 : (decide (active (Replay.seed Diamond.root).tip.ledger ≠ ∅) &&
        decide ((Replay.seed Diamond.root).charges.count (keys.state (Replay.seed Diamond.root).tip.current) < 5)) = true :=
      (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hdirtyRoot, by simp [Replay.seed]⟩
    have hg3 : ((Wire.project wRowB).draft == some Diamond.b.offer.sql) = true := by decide
    have hg4 : decide (active wSB.ledger ≠ ∅) = true := decide_eq_true hdirtyB
    rw [hg1, hg2]
    change (do
      guard ((Wire.project wRowB).draft == some Diamond.b.offer.sql)
      let t ← accept Diamond.world Diamond.root Diamond.b.offer Diamond.b.proofOfRun
      guard (decide (active t.ledger ≠ ∅))
      return Replay.advance keys (Replay.seed Diamond.root) (Wire.project wRowB) (some t)) = some cp
    rw [hg3, w_accept_b]
    simp only [guard, ↓reduceIte, pure, bind, Option.bind_some, hg4, Replay.advance, Replay.seed,
      Replay.note, Replay.edge, Wire.project, wRowB, wSql0, wSqlB, Diamond.root,
      List.nil_append, Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
      hk0, heB, cp]
  have hreadJob : Publish.readJob {job with events := ([wRowB].map Wire.pack).map Archive.Record.event} = some cp := by
    have hev : ([wRowB].map Wire.pack).map Archive.Record.event = [wRowB].map Wire.project := rfl
    rw [hev]
    unfold Publish.readJob Publish.restore
    have hg1 : (Diamond.root.ticket.isNone && (Diamond.root.initial == Diamond.root.current) &&
        decide (active Diamond.root.ledger ≠ ∅)) = true := by
      rw [decide_eq_true hdirtyRoot]
      decide
    have hg2 : (0 < 5 && 0 < 5 && 1 < (Meter.limits ⟨5, 4, 5, none, none⟩ 4).hard) = true := by
      decide
    have hg3 : (Publish.agrees ⟨5, 4, 5, none, none⟩ Diamond.root
        ⟨1, 1, 0, 4, Diamond.qB, false, 5⟩ cp && !cp.parents.isEmpty &&
        decide (cp.parents.length ≤ 4)) = true := by
      unfold Publish.agrees
      dsimp only [cp, wSB]
      rw [hcardRoot]
      simp
    dsimp only [job]
    rw [hg1, hg2]
    simp only [guard, ↓reduceIte, pure, bind, Option.bind_some, hrep, hg3]
  have hchk : Wire.checked id wSql0 job [wRowB] = some cp := by
    unfold Wire.checked
    have hg : (wSql0.tree == job.root.current && Wire.consistent wSql0 [wRowB]) = true := by
      dsimp only [job]
      decide
    rw [hg]
    simp only [guard, ↓reduceIte, pure, bind, Option.bind_some]
    exact (Fidelity.Archive.Proof.strictRead id job ([wRowB].map Wire.pack) cp).mpr
      ⟨by decide, hreadJob⟩
  have hne0B : k0 ≠ kB := fun h => by
    have hlex := hc.1 h
    exact absurd hlex (by decide)
  have hne0AB : k0 ≠ kAB := fun h => by
    have hlex := hc.1 h
    exact absurd hlex (by decide)
  have hne0C : k0 ≠ kC := fun h => by
    have hlex := hc.1 h
    exact absurd hlex (by decide)
  have hne0D : k0 ≠ kD := fun h => by
    have hlex := hc.1 h
    exact absurd hlex (by decide)
  have hneBAB : kB ≠ kAB := fun h => by
    have hlex := hc.1 h
    exact absurd hlex (by decide)
  have hneBC : kB ≠ kC := fun h => by
    have hlex := hc.1 h
    exact absurd hlex (by decide)
  have hneBD : kB ≠ kD := fun h => by
    have hlex := hc.1 h
    exact absurd hlex (by decide)
  have hneABC : kAB ≠ kC := fun h => by
    have hlex := hc.1 h
    exact absurd hlex (by decide)
  have hneABD : kAB ≠ kD := fun h => by
    have hlex := hc.1 h
    exact absurd hlex (by decide)
  have hneCD : kC ≠ kD := fun h => by
    have hlex := hc.1 h
    exact absurd hlex (by decide)
  let bill0 : Bills := Meter.bills [k0] []
  let bill1 : Bills := ⟨2, fun j => if j = kB then bill0.used j + 1 else bill0.used j, 1⟩
  let bill2 : Bills := ⟨3, fun j => if j = kAB then bill1.used j + 1 else bill1.used j, 2⟩
  let bill3 : Bills := ⟨4, fun j => if j = kC then bill2.used j + 1 else bill2.used j, 3⟩
  have hu0B : bill0.used kB = 0 := by
    change [k0].count kB + 0 = 0
    rw [List.count_cons, List.count_nil, beq_false_of_ne hne0B]
    rfl
  have hu1AB : bill1.used kAB = 0 := by
    change (if kAB = kB then bill0.used kAB + 1 else bill0.used kAB) = 0
    rw [if_neg (Ne.symm hneBAB)]
    change [k0].count kAB + 0 = 0
    rw [List.count_cons, List.count_nil, beq_false_of_ne hne0AB]
    rfl
  have hu2C : bill2.used kC = 0 := by
    change (if kC = kAB then bill1.used kC + 1 else bill1.used kC) = 0
    rw [if_neg (Ne.symm hneABC)]
    change (if kC = kB then bill0.used kC + 1 else bill0.used kC) = 0
    rw [if_neg (Ne.symm hneBC)]
    change [k0].count kC + 0 = 0
    rw [List.count_cons, List.count_nil, beq_false_of_ne hne0C]
    rfl
  have hdeb1 : debit ⟨5, 20, 5⟩ bill0 kB = some bill1 := by
    unfold debit
    have hcond : bill0.spent < 20 ∧ bill0.trials < 5 ∧ bill0.used kB < 5 := by
      rw [hu0B]
      refine ⟨?_, ?_, by decide⟩
      · change 1 < 20; decide
      · change 0 < 5; decide
    rw [if_pos hcond]
    rfl
  have hdeb2 : debit ⟨5, 20, 5⟩ bill1 kAB = some bill2 := by
    unfold debit
    have hcond : bill1.spent < 20 ∧ bill1.trials < 5 ∧ bill1.used kAB < 5 := by
      rw [hu1AB]
      refine ⟨?_, ?_, by decide⟩
      · change 2 < 20; decide
      · change 1 < 5; decide
    rw [if_pos hcond]
  have hdeb3 : debit ⟨5, 20, 5⟩ bill2 kC = some bill3 := by
    unfold debit
    have hcond : bill2.spent < 20 ∧ bill2.trials < 5 ∧ bill2.used kC < 5 := by
      rw [hu2C]
      refine ⟨?_, ?_, by decide⟩
      · change 3 < 20; decide
      · change 2 < 5; decide
    rw [if_pos hcond]
  have hdecBA : decideStep Diamond.world qBA = some ⟨wSR, v1⟩ := by
    unfold decideStep Fidelity.Path.step cursor input
    dsimp only [qBA]
    rw [w_view_B]
    have hf : Fidelity.Path.fresh v0 ⟨kB, kAB, Diamond.ba⟩ = true := by
      apply (Fidelity.Path.Proof.exact v0 ⟨kB, kAB, Diamond.ba⟩).mpr
      refine ⟨hneBAB, ?_⟩
      simp only [v0, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hne0AB, Ne.symm hneBAB⟩
    rw [hf]
    simp only [guard, ↓reduceIte, pure, bind, Option.bind_some]
    change (Dominance.applyOne Diamond.world wSB Diamond.ba).bind _ = some (⟨wSR, v1⟩ : Fidelity.Path.Cursor)
    have happ : Dominance.applyOne Diamond.world wSB Diamond.ba = some wSR := w_accept_ba
    rw [happ]
    rfl
  have hdecC : decideStep Diamond.world qC = some ⟨wSC, v2⟩ := by
    unfold decideStep Fidelity.Path.step cursor input
    dsimp only [qC]
    rw [w_view_R]
    have hf : Fidelity.Path.fresh v1 ⟨kAB, kC, Diamond.c⟩ = true := by
      apply (Fidelity.Path.Proof.exact v1 ⟨kAB, kC, Diamond.c⟩).mpr
      refine ⟨hneABC, ?_⟩
      simp only [v1, v0, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hneABC, Ne.symm hneBC, Ne.symm hne0C, Ne.symm hneBC⟩
    rw [hf]
    simp only [guard, ↓reduceIte, pure, bind, Option.bind_some]
    change (Dominance.applyOne Diamond.world wSR Diamond.c).bind _ = some (⟨wSC, v2⟩ : Fidelity.Path.Cursor)
    have happ : Dominance.applyOne Diamond.world wSR Diamond.c = some wSC := w_accept_c
    rw [happ]
    rfl
  have hdecD : decideStep Diamond.world qD = some ⟨wSD, v3⟩ := by
    unfold decideStep Fidelity.Path.step cursor input
    dsimp only [qD]
    rw [w_view_C]
    have hf : Fidelity.Path.fresh v2 ⟨kC, kD, Diamond.d⟩ = true := by
      apply (Fidelity.Path.Proof.exact v2 ⟨kC, kD, Diamond.d⟩).mpr
      refine ⟨hneCD, ?_⟩
      simp only [v2, v1, v0, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hneCD, Ne.symm hneABD, Ne.symm hneABD, Ne.symm hneBD,
        Ne.symm hne0D, Ne.symm hneBD⟩
    rw [hf]
    simp only [guard, ↓reduceIte, pure, bind, Option.bind_some]
    change (Dominance.applyOne Diamond.world wSC Diamond.d).bind _ = some (⟨wSD, v3⟩ : Fidelity.Path.Cursor)
    have happ : Dominance.applyOne Diamond.world wSC Diamond.d = some wSD := w_accept_d
    rw [happ]
    rfl
  let st0 : State := start b
  let st1 : State := ⟨⟨wSR, v1⟩, bill1, [wSR], [kB]⟩
  let st2 : State := ⟨⟨wSC, v2⟩, bill2, [wSC, wSR], [kAB, kB]⟩
  let st3 : State := ⟨⟨wSD, v3⟩, bill3, [wSD, wSC, wSR], [kC, kAB, kB]⟩
  have hst0 : st0 = ⟨⟨wSB, v0⟩, bill0, [], []⟩ := rfl
  have hfits0 : Machine.fits st0 qBA := by
    unfold Machine.fits cursor
    rw [hst0]
    dsimp only [qBA]
    rw [w_view_B]
  have hfits1 : Machine.fits st1 qC := by
    unfold Machine.fits cursor
    dsimp only [st1, qC]
    rw [w_view_R]
  have hfits2 : Machine.fits st2 qD := by
    unfold Machine.fits cursor
    dsimp only [st2, qD]
    rw [w_view_C]
  have htick0 : tick (lim b) (decideStep Diamond.world) st0 qBA = some st1 := by
    rw [hlim, hst0]
    unfold tick
    dsimp only [qBA]
    rw [hdeb1]
    simp only [pure, bind, Option.bind_some]
    change some (applyResult ⟨⟨wSB, v0⟩, bill0, [], []⟩ qBA bill1 (decideStep Diamond.world qBA)) = some st1
    rw [hdecBA]
    rfl
  have htick1 : tick (lim b) (decideStep Diamond.world) st1 qC = some st2 := by
    rw [hlim]
    unfold tick
    dsimp only [st1, qC]
    rw [hdeb2]
    simp only [pure, bind, Option.bind_some]
    change some (applyResult st1 qC bill2 (decideStep Diamond.world qC)) = some st2
    rw [hdecC]
    rfl
  have htick2 : tick (lim b) (decideStep Diamond.world) st2 qD = some st3 := by
    rw [hlim]
    unfold tick
    dsimp only [st2, qD]
    rw [hdeb3]
    simp only [pure, bind, Option.bind_some]
    change some (applyResult st2 qD bill3 (decideStep Diamond.world qD)) = some st3
    rw [hdecD]
    rfl
  have hlinked : Linked Diamond.world (lim b) (start b) (requests b) st3 :=
    Linked.cons hfits0 htick0 (Linked.cons hfits1 htick1 (Linked.cons hfits2 htick2 (Linked.nil st3)))
  have henc : ∀ p ∈ b.offers, Encodes Diamond.world c p := by
    intro p hp
    simp only [b, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcleanD : active st3.point.session.ledger = ∅ := by
    change active wSD.ledger = ∅
    exact w_active_emptyMap ∅ {0,1,2,3,4,5}
  exact ⟨b, st3, rfl, ⟨hchk, hc, hagree, henc, hlinked⟩, rfl, rfl, rfl, rfl, rfl, rfl, hcleanD⟩

theorem targets : Goals :=
  ⟨Fidelity.EndToEnd.Proof.origin,
   Fidelity.EndToEnd.Proof.sameRun,
   Fidelity.EndToEnd.Proof.paid,
   Fidelity.EndToEnd.Proof.perLex,
   Fidelity.EndToEnd.Proof.cap,
   Fidelity.EndToEnd.Proof.total,
   Fidelity.EndToEnd.Proof.initialKey,
   Fidelity.EndToEnd.Proof.visited,
   Fidelity.EndToEnd.Proof.priorRepeat,
   Fidelity.EndToEnd.Proof.committed,
   Fidelity.EndToEnd.Proof.refuseSwap,
   Fidelity.EndToEnd.Proof.gate,
   Fidelity.EndToEnd.Proof.acceptedBound,
   Fidelity.EndToEnd.Proof.ticket,
   Fidelity.EndToEnd.Proof.witness⟩

end Fidelity.EndToEnd.Proof
