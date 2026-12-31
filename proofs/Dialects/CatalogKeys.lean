/- Nullable UNIQUE keys and generated columns, for validation/mysql_grouping.py
   (`_solid`, `_row_facts`, `_source_facts`).

   A UNIQUE key admits several rows with NULL. It determines the row only among
   rows whose nullable parts are not NULL. MySQL uses it if WHERE or the ON of a
   join compares these parts directly. A generated column is a function of the
   columns that it reads.

   External premises: name resolution, the declared keys and generation
   expressions, and that a comparison with NULL is NULL. Which of the sound
   dependencies MySQL uses is observed on the engine, not derived. -/
set_option autoImplicit false
namespace CatalogKeys

abbrev Row := Nat → Option Nat

/-! ### Conditions that reject NULL -/

/-- A bare column, or any other expression. -/
inductive Term where
  | col (n : Nat)
  | other (id : Nat)
  deriving Repr, DecidableEq

/-- `cmp` stands for every comparison, LIKE, IN or BETWEEN on its operands. -/
inductive Cond where
  | cmp (op : Nat) (l r : Term)
  | isNull (t : Term)
  | truth (t : Term)
  | raw (id : Nat)
  | not (c : Cond)
  | and (c d : Cond)
  | or (c d : Cond)
  deriving Repr, DecidableEq

structure Meaning where
  op : Nat → Nat → Nat → Bool
  other : Nat → Row → Option Nat
  raw : Nat → Row → Option Bool

variable (M : Meaning)

def Term.eval (e : Row) : Term → Option Nat
  | .col n => e n
  | .other i => M.other i e

def Cond.eval (e : Row) : Cond → Option Bool
  | .cmp o l r => match l.eval M e, r.eval M e with
    | some a, some b => some (M.op o a b)
    | _, _ => none
  | .isNull t => some (t.eval M e).isNone
  | .truth t => (t.eval M e).map (· != 0)
  | .raw i => M.raw i e
  | .not c => (c.eval e).map (!·)
  | .and c d => match c.eval e, d.eval e with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .or c d => match c.eval e, d.eval e with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none

def Term.cols : Term → List Nat
  | .col n => [n]
  | .other _ => []

/-- Columns that are not NULL if the condition has the given truth value. -/
def rejects : Bool → Cond → List Nat
  | _, .cmp _ l r => l.cols ++ r.cols
  | _, .truth t => t.cols
  | true, .isNull _ => []
  | false, .isNull t => t.cols
  | _, .raw _ => []
  | v, .not c => rejects (!v) c
  | true, .and c d => rejects true c ++ rejects true d
  | false, .and _ _ => []
  | false, .or c d => rejects false c ++ rejects false d
  | true, .or _ _ => []

theorem Term.cols_eval {M : Meaning} {e : Row} {t : Term} {n : Nat} (h : n ∈ t.cols) :
    t.eval M e = e n := by
  cases t with
  | col m => simp only [Term.cols, List.mem_singleton] at h; subst h; rfl
  | other i => simp [Term.cols] at h

theorem rejects_sound {M : Meaning} {e : Row} (c : Cond) :
    ∀ v, c.eval M e = some v → ∀ n ∈ rejects v c, e n ≠ none := by
  induction c with
  | cmp o l r =>
    intro v h n hn
    have hn : n ∈ l.cols ++ r.cols := by cases v <;> exact hn
    simp only [Cond.eval] at h
    split at h
    · next a b ha hb =>
      rcases List.mem_append.1 hn with hn | hn
      · rw [← Term.cols_eval (M := M) (e := e) hn, ha]; simp
      · rw [← Term.cols_eval (M := M) (e := e) hn, hb]; simp
    · cases h
  | isNull t =>
    intro v h n hn
    cases v with
    | true => simp [rejects] at hn
    | false =>
      simp only [rejects] at hn
      simp only [Cond.eval, Option.some.injEq] at h
      rw [← Term.cols_eval (M := M) (e := e) hn]
      intro h0; rw [h0] at h; cases h
  | truth t =>
    intro v h n hn
    have hn : n ∈ t.cols := by cases v <;> exact hn
    simp only [Cond.eval] at h
    rw [← Term.cols_eval (M := M) (e := e) hn]
    intro h0; rw [h0] at h; cases h
  | raw i => intro v _ n hn; cases v <;> simp [rejects] at hn
  | not c ih =>
    intro v h n hn
    have hn : n ∈ rejects (!v) c := by cases v <;> exact hn
    refine ih (!v) ?_ n hn
    simp only [Cond.eval] at h
    cases hc : c.eval M e with
    | none => rw [hc] at h; cases h
    | some b => rw [hc] at h; cases b <;> cases v <;> simp_all
  | and c d ihc ihd =>
    intro v h n hn
    cases v with
    | false => simp [rejects] at hn
    | true =>
      simp only [Cond.eval] at h
      split at h <;> try cases h
      next hc hd =>
        rcases List.mem_append.1 hn with hn | hn
        · exact ihc true hc n hn
        · exact ihd true hd n hn
  | or c d ihc ihd =>
    intro v h n hn
    cases v with
    | true => simp [rejects] at hn
    | false =>
      simp only [Cond.eval] at h
      split at h <;> try cases h
      next hc hd =>
        rcases List.mem_append.1 hn with hn | hn
        · exact ihc false hc n hn
        · exact ihd false hd n hn

/-- If both sides of OR reject a column, also a different one, then the row is
not the row of NULLs that an outer join adds. -/
theorem or_row {M : Meaning} {e : Row} {c d : Cond} {m n : Nat} (hm : m ∈ rejects true c) (hn : n ∈ rejects true d)
    (h : (Cond.or c d).eval M e = some true) : ∃ k, e k ≠ none := by
  by_cases hc : c.eval M e = some true
  · exact ⟨m, rejects_sound (M := M) c true hc m hm⟩
  · refine ⟨n, rejects_sound (M := M) d true ?_ n hn⟩
    simp only [Cond.eval] at h
    split at h <;> first | contradiction | assumption | cases h

/-! ### Keys -/

def Agree (K : List Nat) (e f : Row) : Prop := ∀ c ∈ K, e c = f c

/-- UNIQUE: rows equal and not NULL on all of the key are the same row. -/
def Unique (R : Row → Prop) (key : List Nat) : Prop :=
  ∀ e f, R e → R f → (∀ c ∈ key, e c ≠ none) → Agree key e f → e = f

def NotNull (R : Row → Prop) (cs : List Nat) : Prop := ∀ e, R e → ∀ c ∈ cs, e c ≠ none

/-- WHERE, or the ON of an inner join. `nullable` are the nullable key parts. -/
theorem key_where {M : Meaning} {R : Row → Prop} {key nullable : List Nat} {w : Cond}
    (u : Unique R key) (nn : NotNull R (key.filter (!nullable.contains ·)))
    (hw : ∀ c ∈ nullable, c ∈ rejects true w) {e f : Row} (he : R e) (hf : R f)
    (we : w.eval M e = some true) (h : Agree key e f) : e = f := by
  refine u e f he hf (fun c hc => ?_) h
  by_cases hn : c ∈ nullable
  · exact rejects_sound w true we c (hw c hn)
  · exact nn e he c (List.mem_filter.2 ⟨hc, by simpa using hn⟩)

/-- The columns of the right side in one result row of R1 LEFT JOIN R2 ON on. -/
def right (o : Option Row) : Row := fun c => o.bind (· c)

/-- An unmatched row, or a row of R2 that satisfies ON with some left row. -/
def Joined {L : Type} (R : Row → Prop) (on : L → Row → Prop) : Option Row → Prop
  | none => True
  | some e => R e ∧ ∃ l, on l e

/-- The key also holds below an outer join whose own ON rejects NULL. Rows
added by the join have NULL in every column, and no matched row has NULL in the
key. The key must not be empty. -/
theorem key_on {L : Type} {R : Row → Prop} {key : List Nat} {on : L → Row → Prop}
    (u : Unique R key) (some_col : key ≠ []) (hon : ∀ l e, R e → on l e → ∀ c ∈ key, e c ≠ none)
    {o p : Option Row} (ho : Joined R on o) (hp : Joined R on p)
    (h : Agree key (right o) (right p)) : right o = right p := by
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil key some_col
  match o, p with
  | none, none => rfl
  | some e, none =>
    obtain ⟨he, l, hl⟩ := ho
    exact absurd (h k hk) (hon l e he hl k hk)
  | none, some f =>
    obtain ⟨hf, l, hl⟩ := hp
    exact absurd (h k hk).symm (hon l f hf hl k hk)
  | some e, some f =>
    obtain ⟨he, l, hl⟩ := ho
    exact congrArg (fun r => right (some r)) (u e f he hp.1 (hon l e he hl) h)

/-! ### Generated columns -/

/-- x is computed from the columns that its expression reads. -/
def Generated (R : Row → Prop) (x : Nat) (reads : List Nat) (g : Row → Option Nat) : Prop :=
  (∀ e, R e → e x = g e) ∧ ∀ e f, Agree reads e f → g e = g f

theorem generated {R : Row → Prop} {x : Nat} {reads : List Nat} {g : Row → Option Nat}
    (h : Generated R x reads g) {e f : Row} (he : R e) (hf : R f) (a : Agree reads e f) : e x = f x := by
  rw [h.1 e he, h.1 f hf, h.2 e f a]

/-- Reading more columns than reported is harmless. -/
theorem generated_wider {R : Row → Prop} {x : Nat} {reads more : List Nat} {g : Row → Option Nat}
    (h : Generated R x reads g) (sub : ∀ c ∈ reads, c ∈ more) : Generated R x more g :=
  ⟨h.1, fun e f a => h.2 e f fun c hc => a c (sub c hc)⟩

/-- UNIQUE on a prefix is a sound key as well. MySQL does not use it. -/
theorem prefix_key {R : Row → Prop} {u : Nat} {cut : Nat → Nat}
    (h : ∀ e f, R e → R f → e u ≠ none → (e u).map cut = (f u).map cut → e = f) : Unique R [u] := by
  intro e f he hf hn a
  exact h e f he hf (hn u (by simp)) (by rw [a u (by simp)])

/-! ### Why the limits are needed -/

/-- Two rows with NULL in the key can differ elsewhere. -/
theorem null_repeats : ∃ (R : Row → Prop) (e f : Row), Unique R [0] ∧ R e ∧ R f ∧ Agree [0] e f ∧ e 1 ≠ f 1 := by
  refine ⟨fun e => e 0 = none, fun _ => none, fun n => if n = 1 then some 1 else none, ?_, rfl, by simp, ?_, by simp⟩
  · intro e _ he _ hn; exact absurd he (hn 0 (by simp))
  · intro c hc; simp only [List.mem_singleton] at hc; subst hc; simp

/-- OR gives no rejection: u > 1 OR a > 1 is TRUE for u NULL. -/
theorem or_keeps_null : ∃ (M : Meaning) (e : Row), e 1 = none ∧
    (Cond.or (.cmp 0 (.col 1) (.other 0)) (.cmp 0 (.col 0) (.other 0))).eval M e = some true :=
  ⟨⟨fun _ _ _ => true, fun _ _ => some 1, fun _ _ => none⟩, fun n => if n = 0 then some 5 else none, by simp, by
    simp [Cond.eval, Term.eval]⟩

/-- x = COALESCE(b, 0) is not NULL when b is, so b does not determine x once an
outer join adds rows. -/
theorem generated_below_join : ∃ (R : Row → Prop) (g : Row → Option Nat) (e : Row), Generated R 1 [0] g ∧ R e ∧
    right (some e) 0 = right none 0 ∧ right (some e) 1 ≠ right none 1 := by
  refine ⟨fun e => e 1 = some ((e 0).getD 0), fun e => some ((e 0).getD 0), fun n => if n = 1 then some 0 else none,
    ⟨fun _ h => h, fun e f a => by simp only [a 0 (by simp)]⟩, by simp, by simp [right], by simp [right]⟩

/-- What a condition of the given truth value equates. Operator 0 is = and 2 is
<>. Operand 0 is a literal. NOT u means u = 0. -/
def equalities : Bool → Cond → List (List Nat × Nat)
  | true, .cmp 0 l r | false, .cmp 2 l r => match l, r with
    | .col a, .col b => [([a], b), ([b], a)]
    | .col a, .other 0 => [([], a)]
    | _, _ => []
  | false, .truth (.col a) => [([], a)]
  | v, .not c => equalities (!v) c
  | true, .and c d => equalities true c ++ equalities true d
  | false, .or c d => equalities false c ++ equalities false d
  | _, _ => []

/-- Operator 0 is =, operator 2 is <> and operand 0 is a literal. -/
structure Standard (M : Meaning) : Prop where
  eq : ∀ a b, M.op 0 a b = (a == b)
  ne : ∀ a b, M.op 2 a b = !(a == b)
  lit : ∃ v, ∀ e, M.other 0 e = some v

theorem equal_terms {M : Meaning} (std : Standard M) {l r : Term} {e : Row} (h : l.eval M e = r.eval M e) :
    ∀ g ∈ (match l, r with
      | .col a, .col b => [([a], b), ([b], a)]
      | .col a, .other 0 => [([], a)]
      | _, _ => ([] : List (List Nat × Nat))),
      ∀ f : Row, l.eval M f = r.eval M f → Agree g.1 e f → e g.2 = f g.2 := by
  obtain ⟨v, hv⟩ := std.lit
  intro g hg f hf ag
  split at hg
  · next a b =>
    simp only [Term.eval] at h hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · have := ag a (by simp); simp only [← h, ← hf]; exact this
    · have := ag b (by simp); simp only [h, hf]; exact this
  · next a =>
    simp only [List.mem_singleton] at hg
    subst hg
    simp only [Term.eval, hv] at h hf
    simp only [h, hf]
  · simp at hg

/-- Rows on which a condition has the same truth value keep its equalities. -/
theorem equalities_sound {M : Meaning} (std : Standard M) {e f : Row}
    (c : Cond) : ∀ v, c.eval M e = some v → c.eval M f = some v →
      ∀ g ∈ equalities v c, Agree g.1 e f → e g.2 = f g.2 := by
  have both : ∀ {o : Nat} {l r : Term} {v : Bool} {e : Row}, (Cond.cmp o l r).eval M e = some v →
      (∀ a b, M.op o a b = v → a = b) → l.eval M e = r.eval M e := by
    intro o l r v e h ho
    simp only [Cond.eval] at h
    split at h
    · next a b ha hb => rw [ha, hb, ho a b (Option.some.inj h)]
    · cases h
  induction c with
  | cmp o l r =>
    intro v he hf g hg
    by_cases h0 : o = 0
    · subst h0
      cases v with
      | false => simp [equalities] at hg
      | true =>
        have ho : ∀ a b, M.op 0 a b = true → a = b := fun a b h => by rw [std.eq] at h; exact eq_of_beq h
        exact equal_terms std (both he ho) g (by simpa only [equalities] using hg) f (both hf ho)
    · by_cases h2 : o = 2
      · subst h2
        cases v with
        | true => simp [equalities] at hg
        | false =>
          have ho : ∀ a b, M.op 2 a b = false → a = b := fun a b h => by rw [std.ne] at h; simpa using h
          exact equal_terms std (both he ho) g (by simpa only [equalities] using hg) f (both hf ho)
      · simp [equalities, h0, h2] at hg
  | isNull t => intro v _ _ g hg; cases v <;> simp [equalities] at hg
  | truth t =>
    intro v he hf g hg
    cases v with
    | true => simp [equalities] at hg
    | false =>
      cases t with
      | other i => simp [equalities] at hg
      | col a =>
        simp only [equalities, List.mem_singleton] at hg
        subst hg
        intro _
        have z : ∀ {e : Row}, (Cond.truth (.col a)).eval M e = some false → e a = some 0 := by
          intro e h
          simp only [Cond.eval, Term.eval] at h
          cases hx : e a with
          | none => rw [hx] at h; cases h
          | some x =>
            rw [hx] at h
            have : x = 0 := by simpa using h
            rw [this]
        exact (z he).trans (z hf).symm
  | raw i => intro v _ _ g hg; cases v <;> simp [equalities] at hg
  | not c ih =>
    intro v he hf g hg
    have hg : g ∈ equalities (!v) c := by cases v <;> exact hg
    have flip : ∀ {e : Row}, (Cond.not c).eval M e = some v → c.eval M e = some (!v) := by
      intro e h
      simp only [Cond.eval] at h
      cases hc : c.eval M e with
      | none => rw [hc] at h; cases h
      | some b => rw [hc] at h; cases b <;> cases v <;> simp_all
    exact ih (!v) (flip he) (flip hf) g hg
  | and c d ihc ihd =>
    intro v he hf g hg
    cases v with
    | false => simp [equalities] at hg
    | true =>
      have parts : ∀ {e : Row}, (Cond.and c d).eval M e = some true → c.eval M e = some true ∧ d.eval M e = some true := by
        intro e h
        simp only [Cond.eval] at h
        split at h <;> first | exact ⟨by assumption, by assumption⟩ | cases h
      rcases List.mem_append.1 hg with hg | hg
      · exact ihc true (parts he).1 (parts hf).1 g hg
      · exact ihd true (parts he).2 (parts hf).2 g hg
  | or c d ihc ihd =>
    intro v he hf g hg
    cases v with
    | true => simp [equalities] at hg
    | false =>
      have parts : ∀ {e : Row}, (Cond.or c d).eval M e = some false → c.eval M e = some false ∧ d.eval M e = some false := by
        intro e h
        simp only [Cond.eval] at h
        split at h <;> first | exact ⟨by assumption, by assumption⟩ | cases h
      rcases List.mem_append.1 hg with hg | hg
      · exact ihc false (parts he).1 (parts hf).1 g hg
      · exact ihd false (parts he).2 (parts hf).2 g hg

/-! ### Decision table

n has a, u with a nullable UNIQUE key, b, and x generated from b. z has i. -/

def ncols : List Nat := [0, 1, 2, 3]

def keyFacts (c : Cond) : List (List Nat × Nat) :=
  if (rejects true c).contains 1 then ncols.map ([1], ·) else []

def pass (fs : List (List Nat × Nat)) (k : List Nat) : List Nat :=
  fs.foldl (fun k f => if f.1.all k.contains && !k.contains f.2 then f.2 :: k else k) k

def closure (fs : List (List Nat × Nat)) (k : List Nat) : List Nat :=
  (List.range (fs.length + 1)).foldl (fun k _ => pass fs k) k

theorem pass_keeps {P : Nat → Prop} : ∀ (fs : List (List Nat × Nat)) (k : List Nat),
    (∀ f ∈ fs, (∀ c ∈ f.1, P c) → P f.2) → (∀ c ∈ k, P c) → ∀ c ∈ pass fs k, P c := by
  intro fs
  induction fs with
  | nil => intro k _ hk; exact hk
  | cons f fs ih =>
    intro k h hk
    refine ih _ (fun g hg => h g (List.mem_cons_of_mem _ hg)) ?_
    dsimp only
    split
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
      intro c hmem
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact h f List.mem_cons_self fun d hd => hk d (hc.1 d hd)
      · exact hk c hmem
    · exact hk

theorem closure_keeps {P : Nat → Prop} {fs : List (List Nat × Nat)} {k : List Nat}
    (h : ∀ f ∈ fs, (∀ c ∈ f.1, P c) → P f.2) (hk : ∀ c ∈ k, P c) : ∀ c ∈ closure fs k, P c := by
  unfold closure
  generalize List.range (fs.length + 1) = steps
  induction steps generalizing k with
  | nil => exact hk
  | cons _ steps ih => exact ih (pass_keeps fs k h hk)

/-- Where the condition stands. `preserved` is n LEFT JOIN z ON. -/
inductive Mode where
  | filter | inner | nullable | preserved
  deriving Repr, DecidableEq

def Cond.reads : Cond → List Nat
  | .cmp _ l r => l.cols ++ r.cols
  | .isNull t | .truth t => t.cols
  | .raw _ => [1]
  | .not c => c.reads
  | .and c d | .or c d => c.reads ++ d.reads

/-- Facts of the block. Below an outer join only facts inside the weak side
that are NULL together, and what ON takes from the other columns that it reads. -/
def facts (m : Mode) (c : Cond) : List (List Nat × Nat) :=
  let eqs := equalities true c
  let below (weak : List Nat) (known : List (List Nat × Nat)) :=
    let lhs := c.reads.filter (!weak.contains ·)
    known.filter (fun f => !f.1.isEmpty && (f.2 :: f.1).all weak.contains) ++
      ((closure known lhs).filter weak.contains).map (lhs, ·)
  match m with
  | .filter | .inner => ([2], 3) :: keyFacts c ++ eqs
  | .preserved => ([2], 3) :: below [4] eqs
  | .nullable => below ncols (keyFacts c ++ eqs)

/-- Every decision for WHERE or an inner join holds on rows of the block. The
left join follows from key_on and from the join rules of GroupDependencies. -/
theorem filter_sound {M : Meaning} (std : Standard M) {R : Row → Prop} {g : Row → Option Nat} {m : Mode} {c : Cond}
    (hm : m = .filter ∨ m = .inner) (made : Generated R 3 [2] g)
    (key : ∀ e f, R e → R f → e 1 ≠ none → e 1 = f 1 → Agree ncols e f)
    {e f : Row} (he : R e) (hf : R f) (ce : c.eval M e = some true) (cf : c.eval M f = some true)
    {keys : List Nat} (h : Agree keys e f) : Agree (closure (facts m c) keys) e f := by
  have all : ∀ k ∈ ([2], 3) :: keyFacts c ++ equalities true c, Agree k.1 e f → e k.2 = f k.2 := by
    intro k hk ag
    rcases List.mem_append.1 hk with hk | hk
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact generated made he hf ag
      · unfold keyFacts at hk
        split at hk
        · next hr =>
          obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hk
          exact key e f he hf (rejects_sound c true ce 1 (List.contains_iff_mem.1 hr)) (ag 1 (by simp)) n hn
        · cases hk
    · exact equalities_sound std c true ce cf k hk ag
  refine closure_keeps (P := fun n => e n = f n) (fun k hk ag => ?_) h
  rcases hm with rfl | rfl <;> exact all k hk ag

def atoms : List (String × Cond) :=
  let u := Term.col 1; let k := Term.other 0
  [("n.u = 1", .cmp 0 u k), ("n.u > 1", .cmp 1 u k), ("n.u <> 1", .cmp 2 u k), ("n.u = n.a", .cmp 0 u (.col 0)),
   ("n.u = z.i", .cmp 0 u (.col 4)), ("n.u > z.i", .cmp 1 u (.col 4)), ("n.u LIKE '1%'", .cmp 3 u k),
   ("n.u IN (1, 2)", .cmp 4 u k), ("n.u BETWEEN 1 AND 2", .cmp 5 u k), ("n.u", .truth u), ("n.u IS NULL", .isNull u),
   ("n.u + 1 > 2", .cmp 1 (.other 1) k), ("COALESCE(n.u, 0) = 1", .cmp 0 (.other 2) k), ("n.u <=> 1", .raw 0),
   ("n.a = z.i", .cmp 0 (.col 0) (.col 4)), ("n.b = 1", .cmp 0 (.col 2) k), ("n.x = z.i", .cmp 0 (.col 3) (.col 4))]

def conditions : List (String × Cond) :=
  let a : String × Cond := ("n.a > 1", .cmp 1 (.col 0) (.other 0))
  let v : String × Cond := ("n.u > 0", .cmp 1 (.col 1) (.other 0))
  atoms.flatMap fun (s, c) =>
    [(s, c), (s!"NOT ({s})", .not c), (s!"({s} OR {a.1})", .or c a.2), (s!"NOT ({s} OR {a.1})", .not (.or c a.2)),
     (s!"NOT ({s} AND {a.1})", .not (.and c a.2)), (s!"{s} AND {v.1}", .and c v.2)]

/-- COALESCE and arithmetic read u although their term is not a column. -/
def Cond.touches : Cond → Bool
  | .cmp _ (.other n) _ => n > 0
  | .not c => c.touches
  | .and c d | .or c d => c.touches || d.touches
  | _ => false

/-- One bit for each of a, u, b, x and z.i. -/
def line (m : Mode) (label : String) (s : String) (c : Cond) (keys : List Nat) : String :=
  let known := closure (facts m c) keys
  let bits := "".intercalate ((ncols ++ [4]).map fun n => if keys.contains n then "-" else if known.contains n then "1" else "0")
  s!"{label}\t{s}\t{" ".intercalate (keys.map toString)}\t{bits}"

def table : List String :=
  [("where", Mode.filter), ("inner", .inner), ("left", .nullable), ("preserved", .preserved)].flatMap fun (label, m) =>
    conditions.flatMap fun (s, c) => [[1], [2], [4], [0, 2]].map (line m label s c)

end CatalogKeys
