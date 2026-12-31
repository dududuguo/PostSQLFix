import Fidelity.Wire
import Fidelity.Work.Archive
import Fidelity.Work.Keys
set_option autoImplicit false
namespace Fidelity.Wire.Proof
open Suite PostSQLFix.Transport FrontierLab Recovery Archive

private theorem checked_some_iff (f : String → String) (s : Keys.SQL) (j : Publish.Job)
    (xs : List Row) (cp : Replay.Checkpoint) :
    checked f s j xs = some cp ↔
      s.tree = j.root.current ∧ consistent s xs = true ∧ load f true j (xs.map pack) = some cp := by
  unfold checked
  simp only [guard, pure, bind, Option.bind_eq_some_iff, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨_, hguard, hload⟩
    split at hguard
    · rename_i hc
      exact ⟨hc.1, hc.2, hload⟩
    · cases hguard
  · rintro ⟨htree, hcons, hload⟩
    refine ⟨(), ?_, hload⟩
    rw [if_pos ⟨htree, hcons⟩]

private theorem readJob_extract {j : Publish.Job} {cp : Replay.Checkpoint}
    (h : Publish.readJob j = some cp) :
    Replay.replay j.env j.keys j.policy.perState (Replay.seed j.root) j.events = some cp ∧
    cp.parents.length ≤ j.policy.depth := by
  unfold Publish.readJob Publish.restore at h
  simp only [guard, pure, bind, Option.bind_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨_, h1, _, h2, c', hrep, _, h3, hret⟩
  split at h1
  · split at h2
    · split at h3
      · rename_i hc3
        cases hret
        exact ⟨hrep, hc3.2⟩
      · cases h3
    · cases h2
  · cases h1

private theorem map_pack_event (xs : List Row) :
    (xs.map pack).map Record.event = xs.map project := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ih]
    rfl

private theorem count_map_inj {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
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

theorem split : ∀ s xs ys, consistent s (xs ++ ys) = (consistent s xs && consistent (tip s xs) ys) := by
  intro s xs ys
  induction xs generalizing s with
  | nil =>
    simp [consistent, tip]
  | cons x xs ih =>
    simp only [List.cons_append, consistent, tip, List.foldl_cons]
    cases hg : x.grant with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [ih s]
      simp only [tip, Bool.and_assoc]
    | some a =>
      simp only [Option.isSome_some, ↓reduceIte]
      cases hd : x.dst with
      | none =>
        simp
      | some t =>
        simp only [Option.getD_some]
        rw [ih t]
        simp only [tip, Bool.and_assoc]

theorem tipCat : ∀ s xs ys, tip s (xs ++ ys) = tip (tip s xs) ys := by
  intro s xs ys
  simp [tip, List.foldl_append]

theorem splice : ∀ s xs x ys, consistent s (xs ++ x::ys) → x.src = tip s xs := by
  intro s xs x ys h
  rw [Fidelity.Wire.Proof.split, Bool.and_eq_true] at h
  have h2 := h.2
  unfold consistent at h2
  rw [Bool.and_eq_true] at h2
  exact beq_iff_eq.mp h2.1

theorem grant : ∀ s xs, consistent s xs → ∀ x ∈ xs, ∀ a, x.grant = some a →
    a.offer.source = x.src.tree ∧ ∃ t, x.dst = some t ∧ a.offer.sql = t.tree := by
  intro s xs
  induction xs generalizing s with
  | nil =>
    intro _ x hx
    cases hx
  | cons y ys ih =>
    intro h x hx a hg
    unfold consistent at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hsrc, hrest⟩
    have hys : y.src = s := beq_iff_eq.mp hsrc
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hg] at hrest
      cases hd : x.dst with
      | none =>
        rw [hd] at hrest
        cases hrest
      | some t =>
        rw [hd] at hrest
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        exact ⟨hrest.1.1.trans (congrArg Keys.SQL.tree hys.symm), t, rfl, hrest.1.2⟩
    · cases hgy : y.grant with
      | none =>
        rw [hgy] at hrest
        exact ih s hrest x hx' a hg
      | some b =>
        rw [hgy] at hrest
        cases hd : y.dst with
        | none =>
          rw [hd] at hrest
          cases hrest
        | some t =>
          rw [hd] at hrest
          simp only [Bool.and_eq_true] at hrest
          exact ih t hrest.2 x hx' a hg

theorem billed : ∀ c xs k, Keys.Agree c k (corpus xs) →
    Replay.counts k (xs.map project) = charges c xs := by
  intro c xs k hagree
  unfold Replay.counts charges
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  have hmem : x.src ∈ corpus xs := by
    unfold corpus
    rw [List.mem_flatMap]
    exact ⟨x, hx, List.mem_cons_self ..⟩
  exact (hagree x.src hmem).1

theorem labels : ∀ c xs k, Keys.Agree c k (corpus xs) →
    Replay.edges k (xs.map project) = edges c xs := by
  intro c xs k hagree
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have htail : Keys.Agree c k (corpus xs) := by
      intro q hq
      apply hagree q
      unfold corpus at hq ⊢
      rw [List.mem_flatMap] at hq ⊢
      rcases hq with ⟨y, hy, hqy⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hqy⟩
    have hih := ih htail
    have hsrcMem : x.src ∈ corpus (x :: xs) := by
      unfold corpus
      rw [List.mem_flatMap]
      exact ⟨x, List.mem_cons_self .., List.mem_cons_self ..⟩
    have hsrcEq : k.state x.src.tree = c.state x.src.lex := (hagree x.src hsrcMem).1
    cases hd : x.dst with
    | none =>
      simpa [Replay.edges, edges, project, hd] using hih
    | some t =>
      have htMem : t ∈ corpus (x :: xs) := by
        unfold corpus
        rw [List.mem_flatMap]
        exact ⟨x, List.mem_cons_self .., List.mem_cons_of_mem x.src (by simp [hd])⟩
      have htEq : k.edit t.tree = c.edit t.edit := (hagree t htMem).2
      simp only [List.map_cons, Replay.edges, edges, List.flatMap_cons, List.filterMap_cons,
        project, hd, Option.map_some, Option.toList_some, List.map_nil, List.cons_append,
        List.nil_append, Keys.edge]
      rw [hsrcEq, htEq]
      exact congrArg _ hih

theorem rawTip : ∀ E k n cp xs d s, consistent s xs → s.tree = cp.tip.current →
    Replay.replay E k n cp (xs.map project) = some d → d.tip.current = (tip s xs).tree := by
  intro E k n cp xs
  induction xs generalizing cp with
  | nil =>
    intro d s _ hcur hrep
    change some cp = some d at hrep
    cases hrep
    exact hcur.symm
  | cons x xs ih =>
    intro d s hcons hcur hrep
    change (Replay.step E k n cp (project x)).bind
      (fun u => Replay.replay E k n u (xs.map project)) = some d at hrep
    rw [Option.bind_eq_some_iff] at hrep
    rcases hrep with ⟨u, hstep, hrest⟩
    unfold consistent at hcons
    rw [Bool.and_eq_true] at hcons
    rcases hcons with ⟨_, hconsRest⟩
    cases hg : x.grant with
    | none =>
      rw [hg] at hconsRest
      have href := FrontierLab.Replay.Proof.refuse E k n cp (project x) u hstep hg
      have hcur' : s.tree = u.tip.current := hcur.trans (congrArg Session.current href.1.symm)
      have htip : tip s (x :: xs) = tip s xs := by
        simp [tip, hg]
      rw [htip]
      exact ih u d s hconsRest hcur' hrest
    | some a =>
      rw [hg] at hconsRest
      cases hd : x.dst with
      | none =>
        rw [hd] at hconsRest
        cases hconsRest
      | some t =>
        rw [hd] at hconsRest
        simp only [Bool.and_eq_true, beq_iff_eq] at hconsRest
        have hcom := FrontierLab.Replay.Proof.commitStep E k n cp (project x) u a hstep hg
        have hsql : u.tip.current = a.offer.sql :=
          (Suite.Solution.all.integration.sourceIdentity _ _ _ _ _ hcom.1).2.2
        have hcur' : t.tree = u.tip.current := hconsRest.1.2.symm.trans hsql.symm
        have htip : tip s (x :: xs) = tip t xs := by
          simp [tip, hg, hd]
        rw [htip]
        exact ih u d t hconsRest.2 hcur' hrest

theorem legacy : ∀ f s j xs cp, checked f s j xs = some cp →
    load f false j (xs.map pack) = some cp := by
  intro f s j xs cp hchk
  exact Fidelity.Archive.Proof.conservative f j (xs.map pack) cp
    ((checked_some_iff f s j xs cp).mp hchk).2.2

theorem authenticity : ∀ f s j xs cp, checked f s j xs = some cp →
    ∀ pre x post, xs = pre ++ x::post → x.digest = some (f (tip s pre).text) := by
  intro f s j xs cp hchk pre x post hxs
  rcases (checked_some_iff f s j xs cp).mp hchk with ⟨_, hcons, hload⟩
  have hvs := ((Fidelity.Archive.Proof.strictRead f j (xs.map pack) cp).mp hload).1
  have hall := (Fidelity.Archive.Proof.sources f (xs.map pack)).mp hvs
  have hmem : pack x ∈ xs.map pack := by
    apply List.mem_map_of_mem
    rw [hxs]
    simp
  have hdig : x.digest = some (f x.src.text) := hall (pack x) hmem
  have hsrc : x.src = tip s pre := Fidelity.Wire.Proof.splice s pre x post (hxs ▸ hcons)
  rw [hsrc] at hdig
  exact hdig

theorem replay : ∀ f s j xs cp, checked f s j xs = some cp →
    Publish.readJob {j with events := xs.map project} = some cp := by
  intro f s j xs cp hchk
  have hload := ((checked_some_iff f s j xs cp).mp hchk).2.2
  have hread := ((Fidelity.Archive.Proof.strictRead f j (xs.map pack) cp).mp hload).2
  rwa [map_pack_event] at hread

theorem finalTree : ∀ f s j xs cp, checked f s j xs = some cp → cp.tip.current = (tip s xs).tree := by
  intro f s j xs cp hchk
  rcases (checked_some_iff f s j xs cp).mp hchk with ⟨htree, hcons, _⟩
  have hread := Fidelity.Wire.Proof.replay f s j xs cp hchk
  have hrep := (readJob_extract hread).1
  exact Fidelity.Wire.Proof.rawTip j.env j.keys j.policy.perState (Replay.seed j.root)
    xs cp s hcons htree hrep

theorem exactLedger : ∀ f s j xs cp c, checked f s j xs = some cp →
    Keys.Agree c j.keys (corpus xs) → cp.charges = charges c xs ∧ cp.seen = edges c xs := by
  intro f s j xs cp c hchk hagree
  have hread := Fidelity.Wire.Proof.replay f s j xs cp hchk
  have hrep := (readJob_extract hread).1
  have hev := FrontierLab.Replay.Proof.evidence j.env j.keys j.policy.perState
    (Replay.seed j.root) (xs.map project) cp hrep
  simp only [Replay.seed, List.nil_append] at hev
  exact ⟨hev.1.trans (Fidelity.Wire.Proof.billed c xs j.keys hagree),
         hev.2.trans (Fidelity.Wire.Proof.labels c xs j.keys hagree)⟩

theorem stateBudget : ∀ f s j xs cp c, checked f s j xs = some cp →
    Keys.Faithful c → Keys.Agree c j.keys (corpus xs) →
    ∀ l, (xs.map (fun x => x.src.lex)).count l ≤ j.policy.perState := by
  intro f s j xs cp c hchk hfaith hagree l
  have hread := Fidelity.Wire.Proof.replay f s j xs cp hchk
  have hrep := (readJob_extract hread).1
  have hcap := FrontierLab.Replay.Proof.cap j.env j.keys j.policy.perState
    j.root (xs.map project) cp hrep (c.state l)
  have hch := (Fidelity.Wire.Proof.exactLedger f s j xs cp c hchk hagree).1
  rw [hch] at hcap
  have heq : (charges c xs).count (c.state l) = (xs.map (fun x => x.src.lex)).count l := by
    unfold charges
    have hmap : (xs.map fun x => c.state x.src.lex) = (xs.map fun x => x.src.lex).map c.state := by
      rw [List.map_map]
      rfl
    rw [hmap]
    exact count_map_inj hfaith.1 (xs.map fun x => x.src.lex) l
  rw [← heq]
  exact hcap

theorem historyDepth : ∀ f s j xs cp, checked f s j xs = some cp →
    cp.parents.length ≤ j.policy.depth ∧ cp.parents.length ≤ (active j.root.ledger).card := by
  intro f s j xs cp hchk
  have hread := Fidelity.Wire.Proof.replay f s j xs cp hchk
  have hdep := (readJob_extract hread).2
  have hline := (FrontierLab.Publish.Proof.prepared _ cp hread).1
  have hbd := FrontierLab.Spine.Proof.bounded j.env j.root cp.tip cp.parents hline
  unfold Spine.height at hbd
  exact ⟨hdep, by omega⟩

theorem sourceSwap : ∀ s xs x ys u, consistent s (xs ++ x::ys) → u.text ≠ x.src.text →
    consistent s (xs ++ {x with src := u}::ys) = false := by
  intro s xs x ys u hcons hne
  have hsrc : x.src = tip s xs := Fidelity.Wire.Proof.splice s xs x ys hcons
  rw [Fidelity.Wire.Proof.split]
  have hne' : u ≠ tip s xs := by
    intro heq
    apply hne
    rw [heq, hsrc]
  have hfalse : consistent (tip s xs) ({x with src := u} :: ys) = false := by
    unfold consistent
    simp [beq_false_of_ne hne']
  rw [hfalse, Bool.and_false]

theorem aliasGap : ∃ s x, x.src.tree = s.tree ∧ x.src.lex ≠ s.lex ∧
    verifySources id true [pack x] ∧ consistent s [x] = false := by
  let x : Row := ⟨Keys.quoted, none, some Keys.quoted.text, 1, 0, none⟩
  refine ⟨Keys.bare, x, rfl, Fidelity.Keys.Proof.counter.1.symm, ?_, ?_⟩
  · simp [verifySources, authenticated, pack, x]
  · have hne : Keys.quoted ≠ Keys.bare := by
      intro h
      exact Fidelity.Keys.Proof.counter.1 (congrArg Keys.SQL.lex h.symm)
    simp [consistent, x, beq_false_of_ne hne]

theorem targets : Goals :=
  ⟨Fidelity.Wire.Proof.split,
   Fidelity.Wire.Proof.tipCat,
   Fidelity.Wire.Proof.splice,
   Fidelity.Wire.Proof.grant,
   Fidelity.Wire.Proof.billed,
   Fidelity.Wire.Proof.labels,
   Fidelity.Wire.Proof.rawTip,
   Fidelity.Wire.Proof.legacy,
   Fidelity.Wire.Proof.authenticity,
   Fidelity.Wire.Proof.replay,
   Fidelity.Wire.Proof.finalTree,
   Fidelity.Wire.Proof.exactLedger,
   Fidelity.Wire.Proof.stateBudget,
   Fidelity.Wire.Proof.historyDepth,
   Fidelity.Wire.Proof.sourceSwap,
   Fidelity.Wire.Proof.aliasGap⟩

end Fidelity.Wire.Proof
