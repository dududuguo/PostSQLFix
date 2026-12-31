/-!
Columns determined by the grouping keys, for validation/mysql_grouping.py
(`_row_facts`, `_closure`).

A FROM clause is a left-deep sequence of INNER, LEFT and RIGHT joins. ON and
WHERE are conjunctions of column equalities, `column = constant` and other
deterministic conditions, known only by the columns that they read.

External premises, not proved here: SQL parsing and name resolution, that `=`
on two columns means equal values (no conversion between types or collations),
that declared keys hold in the data, and which of the sound dependencies MySQL
itself recognises. The last point is observed on the engine, not derived.
-/
set_option autoImplicit false
namespace GroupDependencies

abbrev Role := Nat
/-- A role and a column number. -/
abbrev Col := Role × Nat
/-- `none` is NULL. -/
abbrev Env := Col → Option Nat
abbrev Rel := Env → Prop

/-- Strength below an outer join. A `safe` fact also has `rhs` NULL whenever all
of `lhs` is NULL, so rows added by the join cannot break it. MySQL uses safe
facts and constants of inner joined rows on the nullable side, but not the
others. That choice loses nothing in soundness and is not derived here. -/
inductive Grade where
  | loose | constant | safe
  deriving Repr, DecidableEq

/-- `lhs` determines `rhs`. -/
structure Fact where
  lhs : List Col
  rhs : Col
  grade : Grade
  deriving Repr, DecidableEq

inductive Term where
  | eq (a b : Col)
  | const (a : Col) (v : Nat)
  /-- Any other deterministic condition, with the columns that it reads and
  those that cannot be NULL when it is TRUE. -/
  | other (id : Nat) (reads strict : List Col)
  deriving Repr, DecidableEq

def Agree (K : List Col) (e f : Env) : Prop := ∀ c ∈ K, e c = f c

def Holds (R : Rel) (d : Fact) : Prop :=
  (∀ e f, R e → R f → Agree d.lhs e f → e d.rhs = f d.rhs) ∧
  (d.grade = .safe → ∀ e, R e → (∀ c ∈ d.lhs, e c = none) → e d.rhs = none)

/-! ### Closure -/

def pass (ds : List Fact) (K : List Col) : List Col :=
  ds.foldl (fun K d => if d.lhs.all K.contains && !K.contains d.rhs then d.rhs :: K else K) K

def closure (ds : List Fact) : Nat → List Col → List Col
  | 0, K => K
  | n + 1, K => closure ds n (pass ds K)

theorem pass_sound {R : Rel} {e f : Env} (he : R e) (hf : R f) :
    ∀ (ds : List Fact) (K : List Col), (∀ d ∈ ds, Holds R d) → Agree K e f →
      Agree (pass ds K) e f := by
  intro ds
  induction ds with
  | nil => intro K _ h; exact h
  | cons d ds ih =>
    intro K hd h
    refine ih _ (fun x hx => hd x (List.mem_cons_of_mem _ hx)) ?_
    dsimp only
    split
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
      intro c hmem
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact (hd d List.mem_cons_self).1 e f he hf fun a ha => h a (hc.1 a ha)
      · exact h c hmem
    · exact h

/-- Rows that agree on the keys agree on every column in the closure. -/
theorem closure_sound {R : Rel} {ds : List Fact} (hd : ∀ d ∈ ds, Holds R d) {e f : Env}
    (he : R e) (hf : R f) : ∀ (n : Nat) (K : List Col), Agree K e f →
      Agree (closure ds n K) e f := by
  intro n
  induction n with
  | zero => intro K h; exact h
  | succ n ih => intro K h; exact ih _ (pass_sound he hf ds K hd h)

/-! ### Conditions -/

/-- Truth of the unmodelled conditions. -/
abbrev Other := Nat → Env → Prop

def Term.reads : Term → List Col
  | .eq a b => [a, b]
  | .const a _ => [a]
  | .other _ cs _ => cs

/-- SQL TRUE. An equality with NULL is not TRUE. -/
def Term.sat (P : Other) (e : Env) : Term → Prop
  | .eq a b => e a = e b ∧ e a ≠ none
  | .const a v => e a = some v
  | .other i _ _ => P i e

def Sat (P : Other) (on : List Term) (e : Env) : Prop := ∀ t ∈ on, t.sat P e

/-- Conditions depend only on the columns that they are said to read. -/
def Reads (P : Other) (on : List Term) : Prop :=
  ∀ i cs ns, Term.other i cs ns ∈ on → ∀ e f, Agree cs e f → (P i e ↔ P i f)

def Term.facts : Term → List Fact
  | .eq a b => [⟨[a], b, .safe⟩, ⟨[b], a, .safe⟩]
  | .const a _ => [⟨[], a, .constant⟩]
  | .other _ _ _ => []

def reads (on : List Term) : List Col := on.flatMap Term.reads
def termFacts (on : List Term) : List Fact := on.flatMap Term.facts

theorem sat_congr {P : Other} {on : List Term} (hr : Reads P on) {e f : Env}
    (h : Agree (reads on) e f) (hs : Sat P on e) : Sat P on f := by
  intro t ht
  have ha : ∀ c ∈ t.reads, e c = f c := fun c hc => h c (List.mem_flatMap.2 ⟨t, ht, hc⟩)
  have := hs t ht
  cases t with
  | eq a b =>
    simp only [Term.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at ha
    simpa only [Term.sat, ha.1, ha.2] using this
  | const a v =>
    simp only [Term.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at ha
    simpa only [Term.sat, ha] using this
  | other i cs ns => exact (hr i cs ns ht e f ha).1 this

theorem term_facts {P : Other} {on : List Term} {R : Rel} (h : ∀ e, R e → Sat P on e) :
    ∀ d ∈ termFacts on, Holds R d := by
  intro d hd
  obtain ⟨t, ht, hd⟩ := List.mem_flatMap.1 hd
  cases t with
  | eq a b =>
    simp only [Term.facts, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine ⟨fun e f he hf hk => ?_, fun _ e he hk => ?_⟩
      · have h1 := (h e he _ ht).1; have h2 := (h f hf _ ht).1
        have := hk a (by simp)
        simp only at h1 h2 ⊢; rw [← h1, ← h2, this]
      · exact absurd (hk a (by simp)) (h e he _ ht).2
    · refine ⟨fun e f he hf hk => ?_, fun _ e he hk => ?_⟩
      · have h1 := (h e he _ ht).1; have h2 := (h f hf _ ht).1
        have := hk b (by simp)
        simp only at h1 h2 ⊢; rw [h1, h2, this]
      · have h1 := h e he _ ht
        exact absurd (h1.1.trans (hk b (by simp))) h1.2
  | const a v =>
    simp only [Term.facts, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    refine ⟨fun e f he hf _ => ?_, fun hs => by simp at hs⟩
    have h1 : e a = some v := h e he _ ht
    have h2 : f a = some v := h f hf _ ht
    exact h1.trans h2.symm
  | other i cs ns => simp [Term.facts] at hd

/-- Removing rows keeps every fact. -/
theorem holds_mono {R S : Rel} (h : ∀ e, S e → R e) {d : Fact} (hd : Holds R d) : Holds S d :=
  ⟨fun e f he hf => hd.1 e f (h e he) (h f hf), fun hs e he => hd.2 hs e (h e he)⟩

/-! ### One join -/

/-- Columns marked by `w` come from `f`, the others from `e`. -/
def mix (w : Col → Bool) (e f : Env) : Env := fun c => if w c then f c else e c

def null : Env := fun _ => none

def Matched (w : Col → Bool) (S W : Rel) (on : Env → Prop) : Rel := fun g =>
  ∃ e f, S e ∧ W f ∧ g = mix w e f ∧ on g

/-- `S` is preserved. Its rows without a match are extended with NULL. -/
def Outer (w : Col → Bool) (S W : Rel) (on : Env → Prop) : Rel := fun g =>
  Matched w S W on g ∨ ∃ e, S e ∧ g = mix w e null ∧ ∀ f, W f → ¬ on (mix w e f)

def Fact.within (d : Fact) (p : Col → Bool) : Bool := p d.rhs && d.lhs.all p

theorem agree_strong {w : Col → Bool} {K : List Col} (hK : ∀ c ∈ K, w c = false) {e f x y : Env} :
    Agree K (mix w e x) (mix w f y) ↔ Agree K e f :=
  ⟨fun h c hc => by simpa [mix, hK c hc] using h c hc,
   fun h c hc => by simpa [mix, hK c hc] using h c hc⟩

theorem strong_fact {w : Col → Bool} {S W : Rel} {on : Env → Prop} {d : Fact}
    (hd : Holds S d) (hw : d.within (fun c => !w c) = true) : Holds (Outer w S W on) d := by
  simp only [Fact.within, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hw
  have key : ∀ g, Outer w S W on g → ∃ e x, S e ∧ g = mix w e x := by
    rintro g (⟨e, f, he, _, hg, _⟩ | ⟨e, he, hg, _⟩)
    · exact ⟨e, f, he, hg⟩
    · exact ⟨e, null, he, hg⟩
  constructor
  · intro g h hg hh ha
    obtain ⟨e, x, he, rfl⟩ := key g hg
    obtain ⟨f, y, hf, rfl⟩ := key h hh
    simpa [mix, hw.1] using hd.1 e f he hf ((agree_strong hw.2).1 ha)
  · intro hs g hg hn
    obtain ⟨e, x, he, rfl⟩ := key g hg
    simpa [mix, hw.1] using hd.2 hs e he fun c hc => by simpa [mix, hw.2 c hc] using hn c hc

/-- A safe fact between columns of the nullable side survives NULL extension. -/
theorem weak_fact {w : Col → Bool} {S W : Rel} {on : Env → Prop} {d : Fact}
    (hd : Holds (Matched w S W on) d) (hs : d.grade = .safe) (hw : d.within w = true) :
    Holds (Outer w S W on) d := by
  simp only [Fact.within, Bool.and_eq_true, List.all_eq_true] at hw
  have hnull : ∀ e, mix w e null d.rhs = none := fun e => by simp [mix, hw.1, null]
  have hl : ∀ e, ∀ c ∈ d.lhs, mix w e null c = none := fun e c hc => by
    simp [mix, hw.2 c hc, null]
  constructor
  · rintro g h (hg | ⟨e, _, rfl, _⟩) (hh | ⟨f, _, rfl, _⟩) ha
    · exact hd.1 g h hg hh ha
    · rw [hnull]; exact hd.2 hs g hg fun c hc => (ha c hc).trans (hl f c hc)
    · rw [hnull]; exact (hd.2 hs h hh fun c hc => (ha c hc).symm.trans (hl e c hc)).symm
    · rw [hnull, hnull]
  · rintro - g (hg | ⟨e, _, rfl, _⟩) hn
    · exact hd.2 hs g hg hn
    · exact hnull e

/-- Rows that agree on every preserved column read by ON have the same matches,
so a nullable column fixed among matches is fixed in the result. -/
theorem on_fact {w : Col → Bool} {S W : Rel} {on : Env → Prop} {K : List Col} {b : Col}
    {grade : Grade} (hb : w b = true) (hK : ∀ c ∈ K, w c = false)
    (cong : ∀ e f x, Agree K e f → on (mix w e x) → on (mix w f x))
    (fixed : ∀ g h, Matched w S W on g → Matched w S W on h → Agree K g h → g b = h b)
    (rejects : grade = .safe → ∀ g, on g → ∃ c ∈ K, g c ≠ none) :
    Holds (Outer w S W on) ⟨K, b, grade⟩ := by
  have hnull : ∀ e, mix w e null b = none := fun e => by simp [mix, hb, null]
  constructor
  · rintro g h (hg | ⟨e, he, rfl, hne⟩) (hh | ⟨f, hf, rfl, hnf⟩) ha
    · exact fixed g h hg hh ha
    · obtain ⟨e, x, _, hx, rfl, hon⟩ := hg
      exact absurd (cong e f x ((agree_strong hK).1 ha) hon) (hnf x hx)
    · obtain ⟨f, x, _, hx, rfl, hon⟩ := hh
      exact absurd (cong f e x (fun c hc => ((agree_strong hK).1 ha c hc).symm) hon) (hne x hx)
    · exact (hnull e).trans (hnull f).symm
  · rintro hs g (hg | ⟨e, _, rfl, _⟩) hn
    · obtain ⟨_, _, _, _, _, hon⟩ := hg
      obtain ⟨c, hc, hne⟩ := rejects hs g hon
      exact absurd (hn c hc) hne
    · exact hnull e

/-! ### The computed facts -/

/-- An equality or constant on a preserved column makes ON reject NULL there. -/
def Term.rejects (w : Col → Bool) : Term → Bool
  | .eq a b => !w a || !w b
  | .const a _ => !w a
  | .other _ _ _ => false

def matchedFacts (w : Col → Bool) (s k : List Fact) (on : List Term) : List Fact :=
  s.filter (·.within fun c => !w c) ++ k.filter (·.within w) ++ termFacts on

/-- `det` is false when MySQL cannot use ON because it is not deterministic. -/
def outerFacts (n : Nat) (w : Col → Bool) (s k : List Fact) (on : List Term) (det : Bool) :
    List Fact :=
  let inner := matchedFacts w s (k.filter (·.grade != .loose)) on
  let key := (reads on).filter fun c => !w c
  let grade := if on.any (Term.rejects w) then Grade.safe else .loose
  s.filter (·.within fun c => !w c) ++
    (k ++ termFacts on).filter (fun d => d.grade == .safe && d.within w) ++
    if det then ((closure inner n key).filter w).map fun b => ⟨key, b, grade⟩ else []

theorem matched_sound {P : Other} {w : Col → Bool} {S W : Rel} {s k : List Fact} {on : List Term}
    (hs : ∀ d ∈ s, Holds S d) (hk : ∀ d ∈ k, Holds W d) :
    ∀ d ∈ matchedFacts w s k on, Holds (Matched w S W (Sat P on)) d := by
  intro d hd
  simp only [matchedFacts, List.mem_append, List.mem_filter] at hd
  rcases hd with (⟨hd, hw⟩ | ⟨hd, hw⟩) | hd
  · exact holds_mono (fun e he => Or.inl he) (strong_fact (hs d hd) hw)
  · simp only [Fact.within, Bool.and_eq_true, List.all_eq_true] at hw
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨e, x, _, hx, rfl, _⟩ ⟨f, y, _, hy, rfl, _⟩ ha
      have := (hk d hd).1 x y hx hy fun c hc => by simpa [mix, hw.2 c hc] using ha c hc
      simpa [mix, hw.1] using this
    · rintro hsafe _ ⟨e, x, _, hx, rfl, _⟩ hn
      have := (hk d hd).2 hsafe x hx fun c hc => by simpa [mix, hw.2 c hc] using hn c hc
      simpa [mix, hw.1] using this
  · exact term_facts (fun e ⟨_, _, _, _, _, h⟩ => h) d hd

theorem outer_sound {P : Other} {w : Col → Bool} {S W : Rel} {s k : List Fact} {on : List Term}
    (n : Nat) (det : Bool) (hr : det = true → Reads P on) (hs : ∀ d ∈ s, Holds S d)
    (hk : ∀ d ∈ k, Holds W d) :
    ∀ d ∈ outerFacts n w s k on det, Holds (Outer w S W (Sat P on)) d := by
  intro d hd
  have hk' : ∀ d ∈ k.filter (·.grade != .loose), Holds W d :=
    fun d hd => hk d (List.mem_filter.1 hd).1
  have hm := matched_sound (P := P) (w := w) (on := on) hs hk'
  have ha := matched_sound (P := P) (w := w) (on := on) hs hk
  simp only [outerFacts, List.mem_append, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hd
  rcases hd with (⟨hd, hw⟩ | ⟨hd, hsafe, hw⟩) | hd
  · exact strong_fact (hs d hd) hw
  · refine weak_fact (ha d ?_) hsafe hw
    simp only [matchedFacts, List.mem_append, List.mem_filter]
    exact hd.elim (fun h => .inl (.inr ⟨h, hw⟩)) .inr
  split at hd
  case isFalse => simp at hd
  case isTrue hdet =>
    replace hr := hr hdet
    simp only [List.mem_map, List.mem_filter] at hd
    obtain ⟨b, ⟨hb, hwb⟩, rfl⟩ := hd
    have hK : ∀ c ∈ (reads on).filter (fun c => !w c), w c = false := by
      intro c hc; simpa using (List.mem_filter.1 hc).2
    refine on_fact hwb hK ?_ (fun g h hg hh ha => closure_sound hm hg hh n _ ha b hb) ?_
    · intro e f x ha
      refine sat_congr hr fun c hc => ?_
      cases hwc : w c
      · simpa [mix, hwc] using ha c (List.mem_filter.2 ⟨hc, by simp [hwc]⟩)
      · simp [mix, hwc]
    · intro hrej g hon
      have hrej : on.any (Term.rejects w) = true := by
        by_cases h : on.any (Term.rejects w) = true
        · exact h
        · simp [h] at hrej
      obtain ⟨t, ht, hrt⟩ := List.any_eq_true.1 hrej
      have mem : ∀ c ∈ t.reads, w c = false → c ∈ (reads on).filter fun c => !w c := by
        intro c hc hwc
        exact List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨t, ht, hc⟩, by simp [hwc]⟩
      have hg := hon t ht
      cases t with
      | eq a b =>
        simp only [Term.rejects, Bool.or_eq_true, Bool.not_eq_true'] at hrt
        rcases hrt with h | h
        · exact ⟨a, mem a (by simp [Term.reads]) h, hg.2⟩
        · exact ⟨b, mem b (by simp [Term.reads]) h, fun hn => hg.2 (hg.1.trans hn)⟩
      | const a v =>
        simp only [Term.rejects, Bool.not_eq_true'] at hrt
        have hv : g a = some v := hg
        exact ⟨a, mem a (by simp [Term.reads]) hrt, by simp [hv]⟩
      | other i cs ns => simp [Term.rejects] at hrt

/-! ### A whole FROM clause -/

inductive Kind where
  | inner | left | right
  deriving Repr, DecidableEq

structure Join where
  kind : Kind
  role : Role
  base : List Fact
  on : List Term
  det : Bool
  deriving Repr

def isNew (r : Role) (c : Col) : Bool := c.1 == r
def isOld (r : Role) (c : Col) : Bool := !isNew r c

/-- Rows after one more join. `B r` holds the rows of role `r`. -/
def joinRel (P : Other) (B : Role → Rel) (R : Rel) (j : Join) : Rel :=
  match j.kind with
  | .inner => Matched (isNew j.role) R (B j.role) (Sat P j.on)
  | .left => Outer (isNew j.role) R (B j.role) (Sat P j.on)
  | .right => Outer (isOld j.role) (B j.role) R (Sat P j.on)

def joinFacts (n : Nat) (s : List Fact) (j : Join) : List Fact :=
  match j.kind with
  | .inner => matchedFacts (isNew j.role) s j.base j.on
  | .left => outerFacts n (isNew j.role) s j.base j.on j.det
  | .right => outerFacts n (isOld j.role) j.base s j.on j.det

/-- Later joins first. -/
def fromRel (P : Other) (B : Role → Rel) (r : Role) : List Join → Rel
  | [] => B r
  | j :: js => joinRel P B (fromRel P B r js) j

def fromFacts (n : Nat) (base : List Fact) : List Join → List Fact
  | [] => base
  | j :: js => joinFacts n (fromFacts n base js) j

/-- What the model assumes of the base tables and of ON. -/
def Sound (P : Other) (B : Role → Rel) (js : List Join) : Prop :=
  ∀ j ∈ js, (∀ d ∈ j.base, Holds (B j.role) d) ∧ (j.det = true → Reads P j.on)

theorem from_sound {P : Other} {B : Role → Rel} (n : Nat) {r : Role} {base : List Fact}
    (h0 : ∀ d ∈ base, Holds (B r) d) : ∀ (js : List Join), Sound P B js →
      ∀ d ∈ fromFacts n base js, Holds (fromRel P B r js) d := by
  intro js
  induction js with
  | nil => intro _; exact h0
  | cons j js ih =>
    intro hb
    have h := ih fun x hx => hb x (List.mem_cons_of_mem _ hx)
    obtain ⟨hj, hr⟩ := hb j List.mem_cons_self
    unfold fromFacts fromRel joinFacts joinRel
    cases j.kind with
    | inner => exact matched_sound h hj
    | left => exact outer_sound n _ hr h hj
    | right => exact outer_sound n _ hr hj h

/-! ### Outer joins that a later condition turns into inner joins -/

def Term.strict : Term → List Col
  | .eq a b => [a, b]
  | .const a _ => [a]
  | .other _ _ ns => ns

def strict (on : List Term) : List Col := on.flatMap Term.strict

def Present (N : List Col) (e : Env) : Prop := ∀ c ∈ N, e c ≠ none

def Strict (P : Other) (on : List Term) : Prop :=
  ∀ i cs ns, Term.other i cs ns ∈ on → ∀ e, P i e → Present ns e

theorem sat_present {P : Other} {on : List Term} (hs : Strict P on) {e : Env} (h : Sat P on e) :
    Present (strict on) e := by
  intro c hc
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.1 hc
  have hv := h t ht
  cases t with
  | eq a b =>
    simp only [Term.strict, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hv.2
    · exact fun hn => hv.2 (hv.1.trans hn)
  | const a v =>
    simp only [Term.strict, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    have : e c = some v := hv
    simp [this]
  | other i cs ns => exact hs i cs ns ht e hv c hc

/-- `N` holds columns that are not NULL in the rows still needed. A join whose
nullable side contains such a column keeps its matches only. -/
def tighten : List Col → List Join → List Join
  | _, [] => []
  | N, j :: js =>
    let old := isOld j.role
    let both := (N ++ strict j.on).filter old
    match j.kind with
    | .inner => j :: tighten both js
    | .left => if N.any (isNew j.role) then { j with kind := .inner } :: tighten both js
        else j :: tighten (N.filter old) js
    | .right => if N.any old then { j with kind := .inner } :: tighten both js
        else j :: tighten ((strict j.on).filter old) js

theorem matched_iff {w : Col → Bool} {S W W' : Rel} {on : Env → Prop} {g : Env}
    (h : ∀ e f, on (mix w e f) → g = mix w e f → (W f ↔ W' f)) :
    Matched w S W on g ↔ Matched w S W' on g := by
  constructor
  · rintro ⟨e, f, he, hf, hg, hon⟩
    exact ⟨e, f, he, (h e f (hg ▸ hon) hg).1 hf, hg, hon⟩
  · rintro ⟨e, f, he, hf, hg, hon⟩
    exact ⟨e, f, he, (h e f (hg ▸ hon) hg).2 hf, hg, hon⟩

theorem matched_iff_left {w : Col → Bool} {S S' W : Rel} {on : Env → Prop} {g : Env}
    (h : ∀ e f, on (mix w e f) → g = mix w e f → (S e ↔ S' e)) :
    Matched w S W on g ↔ Matched w S' W on g := by
  constructor
  · rintro ⟨e, f, he, hf, hg, hon⟩
    exact ⟨e, f, (h e f (hg ▸ hon) hg).1 he, hf, hg, hon⟩
  · rintro ⟨e, f, he, hf, hg, hon⟩
    exact ⟨e, f, (h e f (hg ▸ hon) hg).2 he, hf, hg, hon⟩

/-- A row that is not NULL in some column of the nullable side is a match. -/
theorem outer_matched {w : Col → Bool} {S W : Rel} {on : Env → Prop} {g : Env} {c : Col}
    (hc : w c = true) (hg : g c ≠ none) : Outer w S W on g ↔ Matched w S W on g := by
  constructor
  · rintro (h | ⟨e, _, rfl, _⟩)
    · exact h
    · exact absurd (by simp [mix, hc, null]) hg
  · exact Or.inl

theorem swap (r : Role) (e f : Env) : mix (isOld r) e f = mix (isNew r) f e := by
  funext c; by_cases h : isNew r c = true <;> simp [mix, isOld, h]

theorem matched_swap (r : Role) (S W : Rel) (on : Env → Prop) (g : Env) :
    Matched (isOld r) S W on g ↔ Matched (isNew r) W S on g :=
  ⟨fun ⟨e, f, he, hf, hg, h⟩ => ⟨f, e, hf, he, by rw [hg, swap], h⟩,
   fun ⟨e, f, he, hf, hg, h⟩ => ⟨f, e, hf, he, by rw [hg, swap], h⟩⟩

/-- On rows without NULL in `N`, the tightened FROM clause is the original. -/
theorem tighten_same {P : Other} {B : Role → Rel} {r : Role} :
    ∀ (js : List Join) (N : List Col), (∀ j ∈ js, Strict P j.on) → ∀ g, Present N g →
      (fromRel P B r js g ↔ fromRel P B r (tighten N js) g) := by
  intro js
  induction js with
  | nil => intro N _ g _; exact Iff.rfl
  | cons j js ih =>
    intro N hs g hN
    have hsj := hs j List.mem_cons_self
    have ih := fun M => ih M fun x hx => hs x (List.mem_cons_of_mem _ hx)
    -- A matched row takes its old columns from the earlier joins.
    have old : ∀ (M : List Col) (e f : Env), Present M (mix (isNew j.role) e f) →
        Present (M.filter (isOld j.role)) e := by
      intro M e f h c hc
      obtain ⟨hc, ho⟩ := List.mem_filter.1 hc
      have : isNew j.role c = false := by simpa [isOld] using ho
      simpa [mix, this] using h c hc
    have inner : ∀ M : List Col, Present M g →
        (Matched (isNew j.role) (fromRel P B r js) (B j.role) (Sat P j.on) g ↔
          Matched (isNew j.role) (fromRel P B r (tighten ((M ++ strict j.on).filter
            (isOld j.role)) js)) (B j.role) (Sat P j.on) g) := by
      intro M hM
      refine matched_iff_left fun e f hon hg => ih _ e (old _ e f ?_)
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hg ▸ hM c hc
      · exact sat_present hsj hon c hc
    cases hk : j.kind with
    | inner =>
      simp only [tighten, hk, fromRel, joinRel]
      exact inner N hN
    | left =>
      simp only [tighten, hk]
      split
      · next h =>
        obtain ⟨c, hc, hw⟩ := List.any_eq_true.1 h
        simp only [fromRel, joinRel, hk]
        exact (outer_matched hw (hN c hc)).trans (inner N hN)
      · simp only [fromRel, joinRel, hk, Outer]
        refine or_congr (matched_iff_left fun e f _ hg => ih _ e (old _ e f (hg ▸ hN))) ?_
        refine exists_congr fun e => ⟨?_, ?_⟩
        · rintro ⟨he, hg, hne⟩; exact ⟨(ih _ e (old _ e null (hg ▸ hN))).1 he, hg, hne⟩
        · rintro ⟨he, hg, hne⟩; exact ⟨(ih _ e (old _ e null (hg ▸ hN))).2 he, hg, hne⟩
    | right =>
      simp only [tighten, hk]
      split
      · next h =>
        obtain ⟨c, hc, hw⟩ := List.any_eq_true.1 h
        simp only [fromRel, joinRel, hk]
        exact ((outer_matched hw (hN c hc)).trans (matched_swap _ _ _ _ _)).trans (inner N hN)
      · have back : ∀ e f, Sat P j.on (mix (isOld j.role) e f) →
            (fromRel P B r js f ↔
              fromRel P B r (tighten ((strict j.on).filter (isOld j.role)) js) f) := by
          intro e f hon
          rw [swap] at hon
          exact ih _ f (old _ f e (sat_present hsj hon))
        simp only [fromRel, joinRel, hk, Outer]
        refine or_congr (matched_iff fun e f hon _ => back e f hon) ?_
        refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_
        exact forall_congr' fun f => ⟨fun h hf hon => h ((back e f hon).2 hf) hon,
          fun h hf hon => h ((back e f hon).1 hf) hon⟩

theorem tighten_sound {P : Other} {B : Role → Rel} : ∀ (js : List Join) (N : List Col),
    Sound P B js → Sound P B (tighten N js) := by
  intro js
  induction js with
  | nil => intro N h; exact h
  | cons j js ih =>
    intro N h
    have hj := h j List.mem_cons_self
    have ih := fun M => ih M fun x hx => h x (List.mem_cons_of_mem _ hx)
    have put : ∀ (x : Join) (M : List Col), (∀ d ∈ x.base, Holds (B x.role) d) ∧ (x.det = true → Reads P x.on) →
        Sound P B (x :: tighten M js) := by
      intro x M hx y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact ih M y hy
    unfold tighten
    cases j.kind with
    | inner => exact put _ _ hj
    | left => dsimp only; split <;> exact put _ _ hj
    | right => dsimp only; split <;> exact put _ _ hj

/-- MySQL reads the ON of a RIGHT join together with those of the inner joins on
its nullable side. One that is not deterministic makes the whole unusable. The
result says whether the inner joins seen so far are deterministic. -/
def taint : List Join → List Join × Bool
  | [] => ([], true)
  | j :: js =>
    let (js, ok) := taint js
    match j.kind with
    | .inner => (j :: js, ok && j.det)
    | .left => (j :: js, ok)
    | .right => ({ j with det := j.det && ok } :: js, true)

theorem taint_rel (P : Other) (B : Role → Rel) (r : Role) (js : List Join) :
    fromRel P B r (taint js).1 = fromRel P B r js := by
  induction js with
  | nil => rfl
  | cons j js ih => cases hk : j.kind <;> simp [taint, hk, fromRel, joinRel, ih]

theorem taint_sound {P : Other} {B : Role → Rel} (js : List Join) (h : Sound P B js) :
    Sound P B (taint js).1 := by
  induction js with
  | nil => exact h
  | cons j js ih =>
    have hj := h j List.mem_cons_self
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have put : ∀ x : Join, (∀ d ∈ x.base, Holds (B x.role) d) ∧ (x.det = true → Reads P x.on) →
        Sound P B (x :: (taint js).1) := by
      intro x hx y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact ih y hy
    unfold taint
    cases j.kind with
    | inner => exact put _ hj
    | left => exact put _ hj
    | right => exact put _ ⟨hj.1, fun hd => hj.2 (by simp at hd; exact hd.1)⟩

/-- Columns determined by `keys` in FROM, filtered by WHERE. -/
def determined (n : Nat) (base : List Fact) (js : List Join) (wh : List Term)
    (keys : List Col) : List Col :=
  closure (fromFacts n base (taint (tighten (strict wh) js)).1 ++ termFacts wh) n keys

/-- Rows of one group agree on every column that the rule accepts. -/
theorem determined_sound {P : Other} {B : Role → Rel} (n : Nat) (r : Role) (base : List Fact)
    (js : List Join) (wh : List Term) (keys : List Col)
    (h0 : ∀ d ∈ base, Holds (B r) d) (hb : Sound P B js)
    (hs : ∀ j ∈ js, Strict P j.on) (hw : Strict P wh)
    (e f : Env) (he : fromRel P B r js e ∧ Sat P wh e) (hf : fromRel P B r js f ∧ Sat P wh f)
    (hk : Agree keys e f) : ∀ c ∈ determined n base js wh keys, e c = f c := by
  refine closure_sound (R := fun e => fromRel P B r js e ∧ Sat P wh e) ?_ he hf n keys hk
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · have := from_sound n h0 _ (taint_sound _ (tighten_sound js _ hb)) d hd
    rw [taint_rel] at this
    exact holds_mono (fun x h => (tighten_same js _ hs x (sat_present hw h.2)).1 h.1) this
  · exact term_facts (R := fun e => fromRel P B r js e ∧ Sat P wh e) (fun _ h => h.2) d hd

/-- A key with a NOT NULL column gives safe facts. -/
theorem key_fact {R : Rel} (key : List Col) (a : Col) (ha : a ∈ key) (b : Col)
    (unique : ∀ e f, R e → R f → Agree key e f → e = f) (notNull : ∀ e, R e → e a ≠ none) :
    Holds R ⟨key, b, .safe⟩ :=
  ⟨fun e f he hf hk => by rw [unique e f he hf hk], fun _ e he hn => absurd (hn a ha) (notNull e he)⟩

/-! ### Derived tables -/

theorem closure_null {R : Rel} {ds : List Fact}
    (hd : ∀ d ∈ ds, Holds R d ∧ d.grade = .safe) {e : Env} (he : R e) :
    ∀ (n : Nat) (K : List Col), (∀ c ∈ K, e c = none) → ∀ c ∈ closure ds n K, e c = none := by
  have step : ∀ (ds : List Fact), (∀ d ∈ ds, Holds R d ∧ d.grade = .safe) → ∀ K : List Col,
      (∀ c ∈ K, e c = none) → ∀ c ∈ pass ds K, e c = none := by
    intro ds
    induction ds with
    | nil => intro _ K h; exact h
    | cons d ds ih =>
      intro hd K h
      refine ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) _ ?_
      dsimp only
      split
      · next hc =>
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
        intro c hmem
        rcases List.mem_cons.1 hmem with rfl | hmem
        · have hx := hd d List.mem_cons_self
          exact hx.1.2 hx.2 e he fun a ha => h a (hc.1 a ha)
        · exact h c hmem
      · exact h
  intro n
  induction n with
  | zero => intro K h; exact h
  | succ n ih => intro K h; exact ih _ (step ds hd K h)

/-- Output column `c` of a derived table returns the inner column `src c`. -/
def Export (R : Rel) (src : Col → Col) : Rel := fun g => ∃ e, R e ∧ ∀ c, g c = e (src c)

/-- A dependency inside a derived table holds between its unchanged outputs. -/
theorem export_fact {R : Rel} {ds : List Fact} (src : Col → Col) (n : Nat) (lhs : List Col)
    (rhs : Col) (grade : Grade) (hd : ∀ d ∈ ds, Holds R d)
    (hs : grade = .safe → ∀ d ∈ ds, d.grade = .safe)
    (h : src rhs ∈ closure ds n (lhs.map src)) : Holds (Export R src) ⟨lhs, rhs, grade⟩ := by
  constructor
  · rintro g h' ⟨e, he, hg⟩ ⟨f, hf, hh⟩ ha
    have := closure_sound hd he hf n (lhs.map src) (by
      intro c hc
      obtain ⟨a, hm, rfl⟩ := List.mem_map.1 hc
      rw [← hg, ← hh]; exact ha a hm) _ h
    simpa [hg, hh] using this
  · rintro hsafe g ⟨e, he, hg⟩ hn
    have := closure_null (fun d hm => ⟨hd d hm, hs hsafe d hm⟩) he n (lhs.map src) (by
      intro c hc
      obtain ⟨a, hm, rfl⟩ := List.mem_map.1 hc
      rw [← hg]; exact hn a hm) _ h
    simpa [hg] using this

/-- A derived table without GROUP BY that aggregates returns a single row. -/
theorem single_row {R : Rel} (h : ∀ e f, R e → R f → e = f) (c : Col) :
    Holds R ⟨[], c, .constant⟩ :=
  ⟨fun e f he hf _ => by rw [h e f he hf], fun hs => by simp at hs⟩

/-- Inside a materialised table MySQL relates a constant to another column of
the row. The relation is safe only if that column is never NULL. -/
theorem closed_constant {R : Rel} {c : Col} (x : Col) (grade : Grade)
    (h : Holds R ⟨[], c, .constant⟩) (hx : grade = .safe → ∀ e, R e → e x ≠ none) :
    Holds R ⟨[x], c, grade⟩ :=
  ⟨fun e f he hf _ => h.1 e f he hf fun _ hc => by simp at hc,
   fun hs e he hn => absurd (hn x (by simp)) (hx hs e he)⟩

/-! ### Counterexamples. Role 0 is preserved and role 1 is nullable. -/

def row (t u v : Option Nat) : Env := fun c =>
  if c = (0, 0) then t else if c = (1, 0) then u else if c = (1, 1) then v else none

def one (e : Env) : Rel := fun g => g = e
def two (e f : Env) : Rel := fun g => g = e ∨ g = f

/-- `u` is grouped by a nullable key and has the group (NULL, 5). In
`t LEFT JOIN u ON t.x = 1` the key no longer determines the aggregate. -/
theorem null_key_counterexample :
    let w := isNew 1
    let S := two (row (some 1) none none) (row (some 2) none none)
    let W := one (row none none (some 5))
    let d : Fact := ⟨[(1, 0)], (1, 1), .loose⟩
    Holds W d ∧ ¬ Holds (Outer w S W fun e => e (0, 0) = some 1) d := by
  refine ⟨⟨fun e f he hf _ => by rw [he, hf], fun h => by simp at h⟩, fun h => ?_⟩
  have := h.1 (mix (isNew 1) (row (some 1) none none) (row none none (some 5)))
    (mix (isNew 1) (row (some 2) none none) null)
    (.inl ⟨_, _, .inl rfl, rfl, rfl, by simp [mix, isNew, row]⟩)
    (.inr ⟨_, .inr rfl, rfl, fun f _ => by simp [mix, isNew, row]⟩)
    (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; simp [mix, isNew, row, null])
  simp [mix, isNew, row, null] at this

/-- `t LEFT JOIN u ON u.k = 1 AND t.x = 1`: the constant is not determined
unless the preserved column read by ON is. -/
theorem unread_counterexample :
    let W := one (row none (some 1) none)
    let S := two (row (some 1) none none) (row (some 2) none none)
    ¬ Holds (Outer (isNew 1) S W fun e => e (1, 0) = some 1 ∧ e (0, 0) = some 1)
      ⟨[], (1, 0), .loose⟩ := by
  intro W S h
  have := h.1 (mix (isNew 1) (row (some 1) none none) (row none (some 1) none))
    (mix (isNew 1) (row (some 2) none none) null)
    (.inl ⟨_, _, .inl rfl, rfl, rfl, by simp [mix, isNew, row]⟩)
    (.inr ⟨_, .inr rfl, rfl, fun f _ => by simp [mix, isNew, row]⟩)
    (by intro c hc; simp at hc)
  simp [mix, isNew, row, null] at this

/-- `t LEFT JOIN u ON u.k = t.x` gives no dependency from `u.k` back to `t.x`. -/
theorem backward_counterexample :
    let S := two (row (some 1) none none) (row (some 2) none none)
    ¬ Holds (Outer (isNew 1) S (fun _ => False) fun e => e (1, 0) = e (0, 0))
      ⟨[(1, 0)], (0, 0), .loose⟩ := by
  intro S h
  have := h.1 (mix (isNew 1) (row (some 1) none none) null)
    (mix (isNew 1) (row (some 2) none none) null)
    (.inr ⟨_, .inl rfl, rfl, fun _ h => h.elim⟩) (.inr ⟨_, .inr rfl, rfl, fun _ h => h.elim⟩)
    (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; simp [mix, isNew, null])
  simp [mix, isNew, row] at this

/-! ### Decisions for the Python comparison

`t` (a key, b) JOIN `u` (k key, m) JOIN `w` (i, j), where `w` is grouped by the
nullable column i. Each line lists the ON of `u`, the ON of `w` and WHERE by
index, then one bit mask of determined columns for each grouping list. -/

def ta : Col := (0, 0)
def tb : Col := (0, 1)
def uk : Col := (1, 0)
def um : Col := (1, 1)
def wi : Col := (2, 0)
def wj : Col := (2, 1)
def columns : List Col := [ta, tb, uk, um, wi, wj]

def above (a b : Col) : Term := .other 0 [a, b] [a, b]
def random : Term := .other 1 [] []

/-- Conditions, and whether they are deterministic. -/
def onU : List (List Term × Bool) :=
  [([.eq uk tb], true), ([.const uk 1], true), ([.eq uk tb, above ta um], true),
   ([.eq um tb], true), ([.const tb 1], true), ([.eq uk tb, random], false)]
def onW : List (List Term × Bool) :=
  [([.eq wi um], true), ([.eq wi tb], true), ([.const wi 1], true),
   ([.eq wi uk, above wj tb], true), ([.const um 1], true), ([.eq wi um, random], false)]
def filters : List (List Term) :=
  [[], [above um tb], [.eq wi ta], [.const tb 1], [.other 2 [wi] []]]
def groups : List (List Col) := [[ta], [tb], [uk], [um], [wi], [wj], [tb, um], [ta, wi]]
def kinds : List Kind := [.inner, .left, .right]

def baseT : List Fact := [⟨[ta], tb, .safe⟩]
def baseU : List Fact := [⟨[uk], um, .safe⟩]
def baseW : List Fact := [⟨[wi], wj, .loose⟩]

def mask (ks : List Col) : Nat :=
  columns.foldr (fun c n => 2 * n + if ks.contains c then 1 else 0) 0

def table : List String :=
  kinds.zipIdx.flatMap fun (k, x) => kinds.zipIdx.flatMap fun (l, y) =>
    onU.zipIdx.flatMap fun (p, i) => onW.zipIdx.flatMap fun (q, j) =>
      filters.zipIdx.map fun (f, h) =>
        "\t".intercalate (([x, y, i, j, h] ++ groups.map fun g =>
          mask (determined 6 baseT [⟨l, 2, baseW, q.1, q.2⟩, ⟨k, 1, baseU, p.1, p.2⟩] f g)).map
            toString)

#guard table.length == 1620
-- GROUP BY t.a in `t LEFT JOIN u ON u.k = t.b`, then the same with RAND() in ON.
#guard mask (determined 6 baseT [⟨.left, 1, baseU, [.eq uk tb], true⟩] [] [ta]) == 15
#guard mask (determined 6 baseT [⟨.left, 1, baseU, [.eq uk tb], false⟩] [] [ta]) == 3

end GroupDependencies
