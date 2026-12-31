import Extension
import AbstractWork.CompTargets
set_option autoImplicit false

namespace AbstractWork.Reg
open AC AbstractAC AbstractAC.PlanSpec AbstractAC.Check AbstractAC.Registry AbstractWork.Comp

section Lift
variable {Q R T L : Type}

def condB (c : LocalChecks Q R L) (q : Q) (d : Draft Q R) (a : Atom Q R) : Bool :=
  c.granted q a.op && c.applyOK d.tip a.op a.after &&
    (c.changes d.tip a.after).all (c.writes q a.op) &&
    ((d.tip,a.op) :: d.pending).all (fun k => c.holds k.1 k.2 a.after)

theorem push_def (c : LocalChecks Q R L) (q : Q) (d : Draft Q R) (a : Atom Q R) :
    push c q d a = if condB c q d a = true then some ⟨a.after, (d.tip,a.op) :: d.pending⟩
      else none := rfl

def liftD (tag : R → T) (d : Draft Q R) : Draft Q T :=
  ⟨d.tip, d.pending.map (fun k => (k.1, tag k.2))⟩

def tagA (tag : R → T) (a : Atom Q R) : Atom Q T := ⟨tag a.op, a.after⟩

structure Agree (tag : R → T) (c : LocalChecks Q R L) (c' : LocalChecks Q T L) : Prop where
  granted : ∀ q r, c'.granted q (tag r) = c.granted q r
  applyOK : ∀ x r y, c'.applyOK x (tag r) y = c.applyOK x r y
  writes : ∀ q r x y, (c'.changes x y).all (c'.writes q (tag r)) = (c.changes x y).all (c.writes q r)
  holds : ∀ x r y, c'.holds x (tag r) y = c.holds x r y

theorem cond_lift {tag : R → T} {c : LocalChecks Q R L} {c' : LocalChecks Q T L}
    (h : Agree tag c c') (q : Q) (d : Draft Q R) (a : Atom Q R) :
    condB c' q (liftD tag d) (tagA tag a) = condB c q d a := by
  simp only [condB, liftD, tagA, List.all_cons, List.all_map, h.granted, h.applyOK, h.writes,
    h.holds, Function.comp_def]

theorem push_lift {tag : R → T} {c : LocalChecks Q R L} {c' : LocalChecks Q T L}
    (h : Agree tag c c') (q : Q) (d : Draft Q R) (a : Atom Q R) :
    push c' q (liftD tag d) (tagA tag a) = (push c q d a).map (liftD tag) := by
  rw [push_def, push_def, cond_lift h]
  cases condB c q d a <;> rfl

theorem fold_lift {tag : R → T} {c : LocalChecks Q R L} {c' : LocalChecks Q T L}
    (h : Agree tag c c') (q : Q) : ∀ (p : Plan Q R) (d : Draft Q R),
    (p.map (tagA tag)).foldlM (push c' q) (liftD tag d) = (p.foldlM (push c q) d).map (liftD tag)
  | [], _ => rfl
  | a :: p, d => by
    simp only [List.map_cons, List.foldlM_cons, push_lift h]
    cases push c q d a with
    | none => rfl
    | some d' => exact fold_lift h q p d'

theorem plan_lift [DecidableEq Q] {tag : R → T} {c : LocalChecks Q R L} {c' : LocalChecks Q T L}
    (h : Agree tag c c') (q y : Q) (p : Plan Q R) :
    plan c' q y (p.map (tagA tag)) = plan c q y p := by
  unfold plan compile
  have := fold_lift h q p ⟨q, []⟩
  simp only [liftD, List.map_nil] at this
  rw [this, List.isEmpty_map]
  cases p.foldlM (push c q) (⟨q, []⟩ : Draft Q R) <;> rfl

end Lift

section Embed
variable {Q R T L V : Type}

theorem last_map (f : Atom Q R → Atom Q T) (hf : ∀ a, (f a).after = a.after) (q : Q) (p : Plan Q R) :
    last q (p.map f) = last q p := by
  unfold last
  rw [List.getLast?_map]
  cases p.getLast? <;> simp [hf]

theorem local_nil (s : Contract Q R L V) (q : Q) : Local s q [] := by
  intro front a rest e
  simp at e

theorem survives_nil (s : Contract Q R L V) (q : Q) : Survives s q [] := by
  intro front a middle b rest e
  simp at e

variable (s : Contract Q R L V) (s' : Contract Q T L V) (tag : R → T)

structure Same : Prop where
  grant : ∀ q r, s'.grant q (tag r) ↔ s.grant q r
  effect : ∀ x r y, s'.effect x (tag r) y ↔ s.effect x r y
  writable : ∀ q r l, s'.writable q (tag r) l ↔ s.writable q r l
  keep : ∀ x r y, s'.keep x (tag r) y ↔ s.keep x r y
  read : ∀ x l, s'.read x l = s.read x l

variable {s s' tag}

theorem step_tag (h : Same s s' tag) (q x : Q) (a : Atom Q R) :
    Step s' q x (tagA tag a) ↔ Step s q x a := by
  unfold Step tagA
  simp only [h.grant, h.effect, h.writable, h.keep, h.read]

theorem local_tag (h : Same s s' tag) (q : Q) : ∀ p : Plan Q R,
    Local s' q (p.map (tagA tag)) ↔ Local s q p := by
  apply snoc_ind
  · exact ⟨fun _ => local_nil s q, fun _ => local_nil s' q⟩
  · intro p a ih
    rw [List.map_append, List.map_singleton, local_snoc, local_snoc, ih,
      last_map (tagA tag) (fun _ => rfl), step_tag h]

theorem survives_tag (h : Same s s' tag) (q : Q) : ∀ p : Plan Q R,
    Survives s' q (p.map (tagA tag)) ↔ Survives s q p := by
  apply snoc_ind
  · exact ⟨fun _ => survives_nil s q, fun _ => survives_nil s' q⟩
  · intro p b ih
    rw [List.map_append, List.map_singleton, survives_snoc, survives_snoc, ih]
    apply and_congr_right
    intro _
    constructor
    · intro H front a middle e
      have := H (front.map (tagA tag)) (tagA tag a) (middle.map (tagA tag)) (by simp [e])
      rw [last_map (tagA tag) (fun _ => rfl)] at this
      exact (h.keep _ _ _).1 this
    · intro H front a middle e
      obtain ⟨l1, l2, rfl, rfl, h2⟩ := List.map_eq_append_iff.1 e
      obtain ⟨a0, m0, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h2
      rw [last_map (tagA tag) (fun _ => rfl)]
      exact (h.keep _ _ _).2 (H l1 a0 m0 rfl)

theorem legal_tag (h : Same s s' tag) (q y : Q) (p : Plan Q R) :
    Legal s' q y (p.map (tagA tag)) ↔ Legal s q y p := by
  rw [legal_iff, legal_iff, local_tag h, survives_tag h, last_map (tagA tag) (fun _ => rfl)]
  simp only [ne_eq, List.map_eq_nil_iff]

end Embed

theorem same_left {Q R S L V : Type} (s : Contract Q R L V) (t : Contract Q S L V) :
    Same s (combine s t) Sum.inl :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ _ => rfl⟩

theorem embed_eq {Q R S : Type} (tag : R → S) (xs : Plan Q R) : embed tag xs = xs.map (tagA tag) := rfl

theorem targets : Registry.Targets where
  sum := by
    intro Q R S L V s t c d hs ht _
    refine ⟨hs.separates, hs.diff, ?_, ?_, ?_, ?_⟩
    · intro q r
      cases r with
      | inl r => exact hs.menu q r
      | inr r => exact ht.menu q r
    · intro q r l
      cases r with
      | inl r => exact hs.mask q r l
      | inr r => exact ht.mask q r l
    · intro x r y
      cases r with
      | inl r => exact hs.action x r y
      | inr r => exact ht.action x r y
    · intro x r y
      cases r with
      | inl r => exact hs.post x r y
      | inr r => exact ht.post x r y
  left := by
    intro Q R S L _ c d q y p
    rw [embed_eq]
    exact plan_lift (tag := Sum.inl) ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩ q y p
  right := by
    intro Q R S L V _ s t c d hs ht hread q y p
    rw [embed_eq]
    refine plan_lift (tag := Sum.inr) ⟨fun _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ _ => rfl⟩ q y p
    intro q r x z
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    have hm : ∀ l, l ∈ c.changes x z ↔ l ∈ d.changes x z := by
      intro l
      rw [hs.diff, ht.diff, hread, hread]
    constructor
    · intro H l hl
      exact H l ((hm l).2 hl)
    · intro H l hl
      exact H l ((hm l).1 hl)
  oldStreams := by
    intro Q A F R S L V _ _ i t d xs
    have : services (upgrade i t d) = services i := by
      unfold services upgrade
      congr 1
      funext q a
      exact plan_lift (c := i.checks) (c' := extend i.checks d) (tag := Sum.inl)
        ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩ q _ _
    rw [this]
  oldMeaning := by
    intro Q A F R S L V i t d xs sql
    have : meaning (upgrade i t d) = meaning i := by
      unfold meaning upgrade
      congr 1
      funext q a
      exact propext (legal_tag (same_left i.contract t) q _ _)
    rw [this]

end AbstractWork.Reg
