import Suite.Bags
set_option autoImplicit false
namespace Suite.Lab.Bags
open Bag

private lemma keep_beq_iff (a b : Tri) : (keep a == keep b) = true ↔ (a = .yes ↔ b = .yes) := by
  cases a <;> cases b <;> simp [keep]

private lemma one_map_fst_iff {L R : Type} (outer : Bool) (p : Pred L R) (rs : List R) (l : L) :
    (let n := (hits p l rs).length
     if outer then decide (n ≤ 1) else n == 1) = true ↔
    (one outer p rs l).map Prod.fst = [l] := by
  unfold one
  generalize hits p l rs = ys
  cases ys with
  | nil => cases outer <;> simp
  | cons r rs' =>
    cases rs' with
    | nil => cases outer <;> simp
    | cons r2 rs'' => cases outer <;> simp

private lemma one_true_length_pos {L R : Type} (p : Pred L R) (rs : List R) (l : L) :
    1 ≤ (one true p rs l).length := by
  unfold one
  cases hits p l rs with
  | nil => simp
  | cons r rs' => simp

private lemma one_true_length_eq_one_iff {L R : Type} (p : Pred L R) (rs : List R) (l : L) :
    (one true p rs l).length = 1 ↔ (hits p l rs).length ≤ 1 := by
  unfold one
  generalize hits p l rs = ys
  cases ys with
  | nil => simp
  | cons r rs' =>
    cases rs' with
    | nil => simp
    | cons r2 rs'' => simp

private lemma run_true_length_ge {L R : Type} (p : Pred L R) (ls : List L) (rs : List R) :
    ls.length ≤ (run true p ls rs).length := by
  induction ls with
  | nil => simp [run]
  | cons l ls ih =>
    simp only [run, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have h1 := one_true_length_pos p rs l
    omega

private lemma map_fst_filter {L R : Type} (xs : List (L × Option R)) (f : L → Bool) :
    (xs.filter fun v => f v.1).map Prod.fst = (xs.map Prod.fst).filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x.1 <;> simp [h, ih]

private lemma sideOK_permit {db : Nat} {ps : List Permit} {ss : Level} {l : Link}
    {a b c d : Ref} (h : sideOK db ps ss l a b c d = true) :
    ∃ p ∈ ps, p.snapshot = db ∧ p.block = l.block ∧ p.ordinal = l.ordinal := by
  simp only [sideOK, Bool.and_eq_true, beq_iff_eq] at h
  have hc : c ∈ menu db ps l a b := by
    rw [h.2]
    exact List.mem_cons_self
  simp only [menu, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq] at hc
  rcases hc with ⟨p, ⟨hp, ⟨⟨⟨⟨hsnap, hblk⟩, hord⟩, _⟩, _⟩⟩, _⟩
  exact ⟨p, hp, hsnap, hblk, hord⟩

theorem nullLeft : ∀ {K : Type} [DecidableEq K] (v : Option K), sqlEq none v = .unknown := by
  intro K _ v
  cases v <;> rfl

theorem nullRight : ∀ {K : Type} [DecidableEq K] (v : Option K), sqlEq v none = .unknown := by
  intro K _ v
  cases v <;> rfl

theorem conjunct : ∀ a b, keep (sqlAnd a b) = (keep a && keep b) := by
  intro a b
  cases a <;> cases b <;> rfl

theorem comparison : ∀ {L R} (p q : Pred L R) ls rs, same p q ls rs = true ↔
    ∀ l ∈ ls, ∀ r ∈ rs, (p l r = .yes ↔ q l r = .yes) := by
  intro L R p q ls rs
  simp only [same, List.all_eq_true, keep_beq_iff]

theorem frame : ∀ {L R} (p q f : Pred L R) ls rs, same p q ls rs →
    same (fun l r => sqlAnd (p l r) (f l r)) (fun l r => sqlAnd (q l r) (f l r)) ls rs := by
  intro L R p q f ls rs h
  simp only [same, List.all_eq_true, beq_iff_eq] at h ⊢
  intro l hl r hr
  rw [conjunct, conjunct, h l hl r hr]

theorem bagEqual : ∀ {L R} (p q : Pred L R) outer ls rs, same p q ls rs →
    run outer p ls rs = run outer q ls rs := by
  intro L R p q outer ls rs h
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [same, List.all_cons, Bool.and_eq_true] at h
    have hl : ∀ r ∈ rs, keep (p l r) = keep (q l r) := by
      simpa only [List.all_eq_true, beq_iff_eq] using h.1
    have hhits : hits p l rs = hits q l rs := List.filter_congr hl
    have hone : one outer p rs l = one outer q rs l := by simp only [one, hhits]
    simp only [run, List.flatMap_cons, hone]
    exact congrArg (one outer q rs l ++ ·) (ih h.2)

theorem distinguish : ∀ {L R} (p q : Pred L R) ls rs outer, same p q ls rs = false →
    ∃ l ∈ ls, ∃ r ∈ rs, run outer p [l] [r] ≠ run outer q [l] [r] := by
  intro L R p q ls rs outer h
  have hnot : ¬ (∀ l ∈ ls, ∀ r ∈ rs, keep (p l r) = keep (q l r)) := by
    intro hall
    have ht : same p q ls rs = true := by
      simp only [same, List.all_eq_true, beq_iff_eq]
      exact hall
    rw [ht] at h
    exact Bool.false_ne_true h.symm
  push Not at hnot
  rcases hnot with ⟨l, hl, r, hr, hne⟩
  refine ⟨l, hl, r, hr, ?_⟩
  simp only [run, List.flatMap_cons, List.flatMap_nil, List.append_nil, one, hits,
    List.filter_cons, List.filter_nil]
  cases hp : keep (p l r) <;> cases hq : keep (q l r)
  · exact absurd (hp.trans hq.symm) hne
  · cases outer <;> simp
  · cases outer <;> simp
  · exact absurd (hp.trans hq.symm) hne

theorem preserveIff : ∀ {L R} (p : Pred L R) outer ls rs, preserving outer p ls rs = true ↔
    ∀ l ∈ ls, (one outer p rs l).map Prod.fst = [l] := by
  intro L R p outer ls rs
  simp only [preserving, List.all_eq_true, one_map_fst_iff]

theorem preserve : ∀ {L R} (p : Pred L R) outer ls rs, preserving outer p ls rs →
    (run outer p ls rs).map Prod.fst = ls := by
  intro L R p outer ls rs h
  have hall := (preserveIff p outer ls rs).1 h
  clear h
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [run] at ih ⊢
    rw [List.flatMap_cons, List.map_append, hall l List.mem_cons_self,
      ih (fun x hx => hall x (List.mem_cons_of_mem l hx))]
    rfl

theorem outerExact : ∀ {L R} (p : Pred L R) ls rs, preserving true p ls rs = true ↔
    (run true p ls rs).length = ls.length := by
  intro L R p ls rs
  induction ls with
  | nil => simp [preserving, run]
  | cons l ls ih =>
    simp only [preserving, List.all_cons, Bool.and_eq_true, ite_true, decide_eq_true_eq,
      run, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have h1 := one_true_length_pos p rs l
    have h2 : ls.length ≤ (ls.flatMap (one true p rs)).length := run_true_length_ge p ls rs
    have hlen := one_true_length_eq_one_iff p rs l
    constructor
    · rintro ⟨hl, hls⟩
      have htail : (ls.flatMap (one true p rs)).length = ls.length := ih.1 hls
      have hhead : (one true p rs l).length = 1 := hlen.2 hl
      omega
    · intro hsum
      have hhead : (one true p rs l).length = 1 := by omega
      have htail : (ls.flatMap (one true p rs)).length = ls.length := by omega
      exact ⟨hlen.1 hhead, ih.2 htail⟩

theorem postFilter : ∀ {L R} (p : Pred L R) outer ls rs (f : L → Bool), preserving outer p ls rs →
    ((run outer p ls rs).filter fun v => f v.1).map Prod.fst = ls.filter f := by
  intro L R p outer ls rs f h
  rw [map_fst_filter, preserve p outer ls rs h]

theorem commuteSuffix : ∀ {R} (h g : Hop R) xs hs, h.outer = g.outer → h.right = g.right →
    same h.pred g.pred xs h.right → chain xs (h::hs) = chain xs (g::hs) := by
  intro R h g xs hs houter hright hsame
  simp only [chain, List.foldl_cons]
  have hadv : advance h xs = advance g xs := by
    unfold advance
    rw [bagEqual h.pred g.pred h.outer xs h.right hsame, houter, hright]
  rw [hadv]

theorem chainBag : ∀ {R} (xs : List (Row R)) hs, safeChain xs hs →
    (chain xs hs).map (List.drop hs.length) = xs := by
  intro R xs hs
  induction hs generalizing xs with
  | nil =>
    intro _
    simp [chain]
    have hdrop0 : (List.drop 0 : Row R → Row R) = id := funext fun _ => rfl
    rw [hdrop0, List.map_id]
  | cons h hs ih =>
    intro hsafe
    simp only [safeChain, Bool.and_eq_true] at hsafe
    simp only [chain, List.foldl_cons, List.length_cons]
    have hih : (chain (advance h xs) hs).map (List.drop hs.length) = advance h xs :=
      ih (advance h xs) hsafe.2
    have hdrop : (chain (advance h xs) hs).map (List.drop (hs.length + 1)) =
        ((chain (advance h xs) hs).map (List.drop hs.length)).map List.tail := by
      rw [List.map_map]
      congr 1
      funext r
      simp [Function.comp, ← List.drop_one, List.drop_drop, Nat.add_comm]
    rw [show hs.foldl (fun ys h => advance h ys) (advance h xs) = chain (advance h xs) hs from rfl]
    rw [hdrop, hih]
    unfold advance
    rw [List.map_map]
    have hcomp : (List.tail ∘ fun p : Row R × Option R => p.2 :: p.1) = Prod.fst := by
      funext ⟨r, y⟩
      rfl
    rw [hcomp]
    exact preserve h.pred h.outer xs h.right hsafe.1

theorem order : ∀ {R} (xs : List (Row R)) hs gs,
    chain xs (hs ++ gs) = chain (chain xs hs) gs := by
  intro R xs hs gs
  exact List.foldl_append

theorem evidence : ∀ {L R} (qs : List (Test L R)) t, t ∈ certified qs ↔
    (∃ e ∈ qs, e.label = t) ∧ ∀ e ∈ qs, e.label = t →
      (∃ l ∈ e.left, ∃ r ∈ e.right, e.expected l r = .yes) ∧
      (∀ l ∈ e.left, ∀ r ∈ e.right, e.expected l r = .yes ↔ e.actual l r = .yes) := by
  intro L R qs t
  simp only [certified, List.mem_filter, List.mem_map, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne]
  constructor
  · rintro ⟨hex, hall⟩
    refine ⟨hex, ?_⟩
    intro e he hlab
    rcases hall e he with hne | hok
    · exact absurd hlab hne
    · simp only [evidenceOK, Bool.and_eq_true, comparison, List.any_eq_true, keep,
        beq_iff_eq] at hok
      exact ⟨hok.2, hok.1⟩
  · rintro ⟨hex, hall⟩
    refine ⟨hex, ?_⟩
    intro e he
    by_cases hlab : e.label = t
    · right
      rcases hall e he hlab with ⟨hwit, hiff⟩
      simp only [evidenceOK, Bool.and_eq_true, comparison, List.any_eq_true, keep, beq_iff_eq]
      exact ⟨hiff, hwit⟩
    · left
      exact hlab

theorem noEmpty : ∀ {L R} (qs : List (Test L R)) e, e ∈ qs →
    (∀ l ∈ e.left, ∀ r ∈ e.right, e.actual l r ≠ .yes) → e.label ∉ certified qs := by
  intro L R qs e he hno hmem
  have hall := ((evidence qs e.label).1 hmem).2
  rcases hall e he rfl with ⟨⟨l, hl, r, hr, hexp⟩, hiff⟩
  exact hno l hl r hr ((hiff l hl r hr).1 hexp)

theorem conflict : ∀ {L R} (qs : List (Test L R)) e, e ∈ qs →
    same e.expected e.actual e.left e.right = false → e.label ∉ certified qs := by
  intro L R qs e he hfalse hmem
  have hall := ((evidence qs e.label).1 hmem).2
  have hiff := (hall e he rfl).2
  have htrue : same e.expected e.actual e.left e.right = true :=
    (comparison e.expected e.actual e.left e.right).2 hiff
  rw [htrue] at hfalse
  exact Bool.false_ne_true hfalse.symm

theorem appendVeto : ∀ {L R} (qs more : List (Test L R)) e, e ∈ qs →
    e.label ∉ certified qs → e.label ∉ certified (qs ++ more) := by
  intro L R qs more e he hnot hmem
  have hall := ((evidence (qs ++ more) e.label).1 hmem).2
  apply hnot
  apply (evidence qs e.label).2
  refine ⟨⟨e, he, rfl⟩, ?_⟩
  intro e' he' hlab
  exact hall e' (List.mem_append_left more he') hlab

theorem authorized : ∀ {L R} (qs : List (Test L R)) db ss l,
    redirect db (certified qs) ss l → ∃ e ∈ qs, e.label.snapshot = db ∧
      e.label.block = l.block ∧ e.label.ordinal = l.ordinal ∧
      ∀ outer, run outer e.expected e.left e.right = run outer e.actual e.left e.right := by
  intro L R qs db ss l hred
  simp only [redirect, Bool.and_eq_true, Bool.or_eq_true] at hred
  have hperm : ∃ p ∈ certified qs, p.snapshot = db ∧ p.block = l.block ∧ p.ordinal = l.ordinal := by
    rcases hred.2 with hs1 | hs2
    · exact sideOK_permit hs1
    · exact sideOK_permit hs2
  rcases hperm with ⟨p, hp, hsnap, hblk, hord⟩
  rcases (evidence qs p).1 hp with ⟨⟨e, he, hlab⟩, hall⟩
  have hiff := (hall e he hlab).2
  have hsame : same e.expected e.actual e.left e.right = true :=
    (comparison e.expected e.actual e.left e.right).2 hiff
  refine ⟨e, he, ?_, ?_, ?_, fun outer => bagEqual e.expected e.actual outer e.left e.right hsame⟩
  · rw [hlab]; exact hsnap
  · rw [hlab]; exact hblk
  · rw [hlab]; exact hord

theorem cardinalityIsWeak : ∃ p q : Pred Nat Nat, preserving false p [0] [1,2] ∧
    preserving false q [0] [1,2] ∧ run false p [0] [1,2] ≠ run false q [0] [1,2] := by
  refine ⟨fun _ r => if r = 1 then .yes else .no, fun _ r => if r = 2 then .yes else .no, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

theorem targets : Bag.Targets :=
  ⟨nullLeft, nullRight, conjunct, comparison, frame, bagEqual, distinguish, preserveIff, preserve,
    outerExact, postFilter, commuteSuffix, chainBag, order, evidence, noEmpty, conflict, appendVeto,
    authorized, cardinalityIsWeak⟩

end Suite.Lab.Bags
