/- Dependencies between the output columns of a derived table, for
   validation/mysql_grouping.py (`_output_nodes`, `_outputs`).

   A node is an inner column, a computed output, the identity of the inner row
   or the identity of its group. A fact says that two rows equal on lhs are
   equal on rhs. An output depends on the row identity whatever it computes.
   Some window functions and subqueries are determined by less than that.

   External premises: name resolution, declared keys, and that the reported
   inputs of an expression are complete and its functions repeatable. Which
   sound facts MySQL uses is observed on the engine, not derived. -/
set_option autoImplicit false
namespace OutputDependencies

inductive Node where
  | col (n : Nat)
  | row
  | group
  deriving Repr, DecidableEq

/-- As in GroupDependencies.lean. A safe fact also has rhs NULL whenever all of
lhs is NULL. A constant comes from an equality or a literal of merged rows. -/
inductive Grade where
  | loose | constant | safe
  deriving Repr, DecidableEq

structure Fact where
  lhs : List Node
  rhs : Node
  grade : Grade
  deriving Repr, DecidableEq

/-- Rows are indices, so equal rows of a table without a key stay distinct. -/
structure Model (I : Type) where
  val : I → Nat → Option Nat
  same : I → I → Prop

variable {I : Type}

def Eq' (m : Model I) (i j : I) : Node → Prop
  | .col n => m.val i n = m.val j n
  | .row => i = j
  | .group => m.same i j

def Null (m : Model I) (i : I) : Node → Prop
  | .col n => m.val i n = none
  | _ => False

def Holds (m : Model I) (f : Fact) : Prop :=
  ∀ i j, (∀ c ∈ f.lhs, Eq' m i j c) → Eq' m i j f.rhs

def Safe (m : Model I) (f : Fact) : Prop :=
  f.grade = .safe → ∀ i, (∀ c ∈ f.lhs, Null m i c) → Null m i f.rhs

def Valid (m : Model I) (fs : List Fact) : Prop := ∀ f ∈ fs, Holds m f ∧ Safe m f

/-! ### Closure -/

def pass (fs : List Fact) (k : List Node) : List Node :=
  fs.foldl (fun k f => if f.lhs.all k.contains && !k.contains f.rhs then f.rhs :: k else k) k

def closure (fs : List Fact) : Nat → List Node → List Node
  | 0, k => k
  | n+1, k => closure fs n (pass fs k)

/-- Any property of nodes that every fact passes on is passed on by closure. -/
theorem closure_keeps {P : Node → Prop} {fs : List Fact}
    (h : ∀ f ∈ fs, (∀ c ∈ f.lhs, P c) → P f.rhs) :
    ∀ (n : Nat) (k : List Node), (∀ c ∈ k, P c) → ∀ c ∈ closure fs n k, P c := by
  have one : ∀ (gs : List Fact), (∀ f ∈ gs, f ∈ fs) → ∀ k : List Node, (∀ c ∈ k, P c) →
      ∀ c ∈ pass gs k, P c := by
    intro gs
    induction gs with
    | nil => intro _ k hk; exact hk
    | cons f gs ih =>
      intro sub k hk
      refine ih (fun g hg => sub g (List.mem_cons_of_mem _ hg)) _ ?_
      dsimp only
      split
      · next hc =>
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
        intro c hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact h f (sub f (List.mem_cons_self ..)) fun d hd => hk d (hc.1 d hd)
        · exact hk c hmem
      · exact hk
  intro n
  induction n with
  | zero => intro k hk; exact hk
  | succ n ih => intro k hk; exact ih _ (one fs (fun _ h => h) k hk)

theorem closure_equal {m : Model I} {fs : List Fact} (h : Valid m fs) {i j : I} {n : Nat}
    {k : List Node} (hk : ∀ c ∈ k, Eq' m i j c) : ∀ c ∈ closure fs n k, Eq' m i j c :=
  closure_keeps (fun f hf => (h f hf).1 i j) n k hk

theorem closure_null {m : Model I} {fs : List Fact} (h : Valid m fs)
    (safe : ∀ f ∈ fs, f.grade = .safe) {i : I} {n : Nat} {k : List Node}
    (hk : ∀ c ∈ k, Null m i c) : ∀ c ∈ closure fs n k, Null m i c :=
  closure_keeps (fun f hf => (h f hf).2 (safe f hf) i) n k hk

/-! ### Where the facts come from -/

/-- A computed output is a function of the columns that it reads. -/
theorem expression (m : Model I) (reads : List Nat) (out : Nat) (g : Grade)
    (def' : ∀ i j, (∀ c ∈ reads, m.val i c = m.val j c) → m.val i out = m.val j out)
    (strict : g = .safe → ∀ i, (∀ c ∈ reads, m.val i c = none) → m.val i out = none) :
    Holds m ⟨reads.map .col, .col out, g⟩ ∧ Safe m ⟨reads.map .col, .col out, g⟩ := by
  constructor
  · intro i j h
    exact def' i j fun c hc => h (.col c) (List.mem_map_of_mem hc)
  · intro hg i h
    exact strict hg i fun c hc => h (.col c) (List.mem_map_of_mem hc)

/-- Window functions, subqueries and all other outputs. -/
theorem row_any (m : Model I) (refl : ∀ i, m.same i i) (n : Node) (g : Grade) :
    Holds m ⟨[.row], n, g⟩ ∧ Safe m ⟨[.row], n, g⟩ := by
  constructor
  · intro i j h
    have e : i = j := h .row (by simp)
    subst e
    cases n with
    | group => exact refl i
    | _ => rfl
  · intro _ i h
    exact absurd (h .row (by simp)) id

/-- One value for the whole statement: a literal, or a scalar subquery that
reads no column of this row and is repeatable. -/
theorem uniform (m : Model I) (out : Nat) (v : Option Nat) (def' : ∀ i, m.val i out = v) :
    Holds m ⟨[], .col out, .constant⟩ ∧ Safe m ⟨[], .col out, .constant⟩ :=
  ⟨fun i j _ => (def' i).trans (def' j).symm, fun h => by cases h⟩

/-- The default frame of a row: its partition up to its last peer. -/
def frame (m : Model I) (part order : List Nat) (le : List (Option Nat) → List (Option Nat) → Prop)
    (i r : I) : Prop :=
  (∀ c ∈ part, m.val r c = m.val i c) ∧ le (order.map (m.val r)) (order.map (m.val i))

/-- An aggregate over the default frame, or RANK(), which counts the rows
before the peers. Rows equal on PARTITION BY and ORDER BY share the value.
Without both it is one value for all rows. A ROWS frame has no such rule. -/
theorem window_peers (m : Model I) (part order : List Nat) (out : Nat)
    (le : List (Option Nat) → List (Option Nat) → Prop) (agg : (I → Prop) → Option Nat)
    (def' : ∀ i, m.val i out = agg (frame m part order le i)) :
    Holds m ⟨(part ++ order).map .col, .col out, .loose⟩ ∧
      Safe m ⟨(part ++ order).map .col, .col out, .loose⟩ := by
  refine ⟨fun i j h => ?_, fun h => by cases h⟩
  have eq : ∀ c ∈ part ++ order, m.val i c = m.val j c := fun c hc => h (.col c) (List.mem_map_of_mem hc)
  have ho : order.map (m.val i) = order.map (m.val j) :=
    List.map_congr_left fun c hc => eq c (List.mem_append_right _ hc)
  have hf : frame m part order le i = frame m part order le j := by
    funext r
    unfold frame
    rw [ho]
    refine propext ⟨fun ⟨a, b⟩ => ⟨fun c hc => ?_, b⟩, fun ⟨a, b⟩ => ⟨fun c hc => ?_, b⟩⟩
    · exact (a c hc).trans (eq c (List.mem_append_left _ hc))
    · exact (a c hc).trans (eq c (List.mem_append_left _ hc)).symm
  show m.val i out = m.val j out
  rw [def' i, def' j, hf]

/-- A declared key identifies the row. It holds for a key that is never NULL. -/
theorem key_row (m : Model I) (key : List Nat) (g : Grade)
    (unique : ∀ i j, (∀ c ∈ key, m.val i c = m.val j c) → i = j)
    (present : ∀ i, ∃ c ∈ key, m.val i c ≠ none) :
    Holds m ⟨key.map .col, .row, g⟩ ∧ Safe m ⟨key.map .col, .row, g⟩ := by
  constructor
  · intro i j h
    exact unique i j fun c hc => h (.col c) (List.mem_map_of_mem hc)
  · intro _ i h
    obtain ⟨c, hc, hn⟩ := present i
    exact absurd (h (.col c) (List.mem_map_of_mem hc)) hn

/-- Grouping keys identify the group. The NULL group is a group, so this fact
is not safe. -/
theorem keys_group (m : Model I) (keys : List Nat)
    (def' : ∀ i j, m.same i j ↔ ∀ c ∈ keys, m.val i c = m.val j c) :
    Holds m ⟨keys.map .col, .group, .loose⟩ ∧ Safe m ⟨keys.map .col, .group, .loose⟩ := by
  constructor
  · intro i j h
    exact (def' i j).mpr fun c hc => h (.col c) (List.mem_map_of_mem hc)
  · intro h; cases h

/-- An aggregate has one value for each group. -/
theorem aggregate (m : Model I) (out : Nat)
    (def' : ∀ i j, m.same i j → m.val i out = m.val j out) :
    Holds m ⟨[.group], .col out, .safe⟩ ∧ Safe m ⟨[.group], .col out, .safe⟩ := by
  constructor
  · intro i j h; exact def' i j (h .group (by simp))
  · intro _ i h; exact absurd (h .group (by simp)) id

/-- GROUP BY keeps one row of each group, DISTINCT and LIMIT keep some rows. -/
def restrict {J : Type} (m : Model I) (pick : J → I) : Model J :=
  ⟨fun j => m.val (pick j), fun a b => m.same (pick a) (pick b)⟩

theorem restrict_holds {J : Type} {m : Model I} {pick : J → I}
    (inj : ∀ a b, pick a = pick b → a = b) {f : Fact} (h : Holds m f ∧ Safe m f) :
    Holds (restrict m pick) f ∧ Safe (restrict m pick) f := by
  have toEq : ∀ {a b : J} {c : Node}, Eq' (restrict m pick) a b c ↔ Eq' m (pick a) (pick b) c := by
    intro a b c
    cases c with
    | row => exact ⟨fun e => congrArg pick e, inj a b⟩
    | _ => exact Iff.rfl
  have toNull : ∀ {a : J} {c : Node}, Null (restrict m pick) a c ↔ Null m (pick a) c := by
    intro a c; cases c <;> exact Iff.rfl
  constructor
  · intro a b hl
    exact toEq.mpr (h.1 _ _ fun c hc => toEq.mp (hl c hc))
  · intro hg a hl
    exact toNull.mpr (h.2 hg _ fun c hc => toNull.mp (hl c hc))

/-! ### Exported facts -/

def nodes (cs : List Nat) : List Node := cs.map .col

def only (gs : List Grade) (fs : List Fact) : List Fact := fs.filter (gs.contains ·.grade)

def reach (gs : List Grade) (fs : List Fact) (lhs : List Nat) (rhs : Nat) : Bool :=
  (closure (only gs fs) (fs.length + 1) (nodes lhs)).contains (.col rhs)

/-- The strongest grade of lhs → rhs among the outputs. `present` says that a
column of lhs is never NULL. MySQL materialises a stored table and then needs
such a column to keep the dependency below an outer join. -/
def export_ (fs : List Fact) (stored present : Bool) (lhs : List Nat) (rhs : Nat) : Option Grade :=
  if stored then
    if reach [.loose, .constant, .safe] fs lhs rhs then some (if present then .safe else .loose) else none
  else if reach [.safe] fs lhs rhs || present && reach [.loose, .safe] fs lhs rhs then some .safe
  else if reach [.constant, .safe] fs lhs rhs then some .constant
  else if reach [.loose, .constant, .safe] fs lhs rhs then some .loose
  else none

theorem reach_holds {m : Model I} {fs : List Fact} (h : Valid m fs) {gs : List Grade} {lhs : List Nat}
    {rhs : Nat} (hr : reach gs fs lhs rhs = true) (g : Grade) : Holds m ⟨nodes lhs, .col rhs, g⟩ := by
  intro i j hl
  exact closure_equal (fun f hf => h f (List.mem_filter.mp hf).1) hl _ (List.contains_iff_mem.mp hr)

theorem export_sound {m : Model I} {fs : List Fact} (h : Valid m fs) {stored present : Bool}
    {lhs : List Nat} {rhs : Nat} {g : Grade}
    (hp : present = true → ∀ i, ∃ c ∈ lhs, m.val i c ≠ none)
    (he : export_ fs stored present lhs rhs = some g) :
    Holds m ⟨nodes lhs, .col rhs, g⟩ ∧ Safe m ⟨nodes lhs, .col rhs, g⟩ := by
  have vacuous : present = true → Safe m ⟨nodes lhs, .col rhs, g⟩ := by
    intro p _ i hl
    obtain ⟨c, hc, hn⟩ := hp p i
    exact absurd (hl (.col c) (List.mem_map_of_mem hc)) hn
  unfold export_ at he
  split at he
  · split at he
    · next hr =>
      refine ⟨reach_holds h hr g, ?_⟩
      cases hq : present with
      | true => exact vacuous hq
      | false => simp [hq] at he; subst he; intro hg; cases hg
    · cases he
  · split at he
    · next hr =>
      rcases Bool.or_eq_true_iff.mp hr with hr | hr
      · refine ⟨reach_holds h hr g, fun _ i hl => ?_⟩
        refine closure_null (fun f hf => h f (List.mem_filter.mp hf).1) ?_ hl _
          (List.contains_iff_mem.mp hr)
        intro f hf
        simpa using (List.mem_filter.mp hf).2
      · obtain ⟨p, hr⟩ := Bool.and_eq_true_iff.mp hr
        exact ⟨reach_holds h hr g, vacuous p⟩
    · split at he
      · next hr =>
        cases he; exact ⟨reach_holds h hr _, fun hg => by cases hg⟩
      · split at he
        · next hr => cases he; exact ⟨reach_holds h hr _, fun hg => by cases hg⟩
        · cases he

/-- A fact may be used with more columns on the left. -/
theorem wider {m : Model I} {small lhs : List Nat} {rhs : Nat} {g : Grade} (sub : ∀ c ∈ small, c ∈ lhs)
    (h : Holds m ⟨nodes small, .col rhs, g⟩ ∧ Safe m ⟨nodes small, .col rhs, g⟩) :
    Holds m ⟨nodes lhs, .col rhs, g⟩ ∧ Safe m ⟨nodes lhs, .col rhs, g⟩ := by
  have lift : ∀ c ∈ nodes small, c ∈ nodes lhs := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc
    exact List.mem_map_of_mem (sub n hn)
  exact ⟨fun i j hl => h.1 i j fun c hc => hl c (lift c hc),
    fun hg i hl => h.2 hg i fun c hc => hl c (lift c hc)⟩

/-- An outer join adds rows whose outputs are all NULL. Safe facts survive. -/
theorem added_rows {m : Model I} {lhs : List Nat} {rhs : Nat}
    (h : Holds m ⟨nodes lhs, .col rhs, .safe⟩) (s : Safe m ⟨nodes lhs, .col rhs, .safe⟩)
    (i j : Option I) :
    let val : Option I → Nat → Option Nat := fun i n => i.bind (m.val · n)
    (∀ c ∈ lhs, val i c = val j c) → val i rhs = val j rhs := by
  intro val hl
  have null : ∀ i, (∀ c ∈ lhs, m.val i c = none) → m.val i rhs = none := by
    intro i hn
    refine s rfl i fun c hc => ?_
    obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hc
    exact hn n hn'
  match i, j with
  | none, none => rfl
  | some i, none => exact null i hl
  | none, some j => exact (null j fun c hc => (hl c hc).symm).symm
  | some i, some j =>
    refine h i j fun c hc => ?_
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc
    exact hl n hn

/-- The value of an output on the rows of the outer join. -/
def added (m : Model I) (i : Option I) (n : Nat) : Option Nat := i.bind (m.val · n)

/-- An output that is never NULL tells an added row from a real one. -/
theorem live {m : Model I} {p : Nat} (present : ∀ i, m.val i p ≠ none) {i j : Option I}
    (h : added m i p = added m j p) : i.isSome = j.isSome := by
  match i, j with
  | none, none => rfl
  | some _, some _ => rfl
  | some i, none => exact absurd h (present i)
  | none, some j => exact absurd h.symm (present j)

/-- Knowing that, every fact survives the join, whatever its grade. -/
theorem with_live {m : Model I} {lhs : List Nat} {rhs : Nat} {g : Grade}
    (h : Holds m ⟨nodes lhs, .col rhs, g⟩) {i j : Option I} (e : i.isSome = j.isSome)
    (hl : ∀ c ∈ lhs, added m i c = added m j c) : added m i rhs = added m j rhs := by
  match i, j, e with
  | none, none, _ => rfl
  | some i, some j, _ =>
    refine h i j fun c hc => ?_
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc
    exact hl n hn

/-! ### Why the limits are needed -/

/-- COALESCE(b, 0) for b NULL differs from the NULL of an added row. -/
theorem not_strict : ∃ m : Model Unit, Holds m ⟨[.col 0], .col 1, .loose⟩ ∧
    m.val () 0 = none ∧ m.val () 1 ≠ none :=
  ⟨⟨fun _ n => if n = 0 then none else some 0, fun _ _ => True⟩, fun _ _ _ => rfl, rfl, by simp⟩

/-- ROW_NUMBER() is not determined by a column that repeats. MySQL accepts it. -/
theorem row_number : ∃ m : Model Bool, ¬ Holds m ⟨[.col 0], .col 1, .loose⟩ := by
  refine ⟨⟨fun i n => if n = 0 then some 5 else some (if i then 1 else 2), fun _ _ => True⟩, ?_⟩
  intro h
  have := h true false (by simp [Eq'])
  simp [Eq'] at this

/-- NULL in b also comes from an added row, so b does not fix a literal there.
MySQL accepts this one too. -/
theorem literal_needs_live : ∃ (m : Model Unit) (i j : Option Unit), Holds m ⟨[], .col 1, .constant⟩ ∧
    added m i 0 = added m j 0 ∧ added m i 1 ≠ added m j 1 :=
  ⟨⟨fun _ n => if n = 0 then none else some 1, fun _ _ => True⟩, some (), none, fun _ _ _ => rfl, rfl, by simp [added]⟩

/-! ### Decision table

t has the columns a (key), b and c. Outputs are picked from `pool`. -/

inductive Out where
  | a | b | c | succ | coalesce | sum | window | agg | one | total | rank | sub | corr
  deriving Repr, DecidableEq

inductive Mode where
  | plain | distinct | group (keys : List Out)
  deriving Repr, DecidableEq

def Out.id : Out → Nat
  | .a => 0 | .b => 1 | .c => 2 | .succ => 3 | .coalesce => 4 | .sum => 5 | .window => 6 | .agg => 7 | .one => 8
  | .total => 10 | .rank => 11 | .sub => 12 | .corr => 13

/-- 0: no filter, 1: c = 1, 2: c = b. -/
def filterFacts : Nat → List Fact
  | 1 => [⟨[], .col 2, .constant⟩]
  | 2 => [⟨[.col 1], .col 2, .safe⟩, ⟨[.col 2], .col 1, .safe⟩]
  | _ => []

/-- `window` is SUM(b) OVER (PARTITION BY c). c alone determines it by
`window_peers`, but MySQL also asks for the argument. -/
def outFacts : Out → List Fact
  | .succ => [⟨[.col 1], .col 3, .safe⟩]
  | .coalesce => [⟨[.col 1], .col 4, .loose⟩]
  | .sum => [⟨[.col 1, .col 2], .col 5, .safe⟩]
  | .window => [⟨[.row], .col 6, .safe⟩, ⟨[.col 1, .col 2], .col 6, .loose⟩]
  | .agg => [⟨[.group], .col 7, .safe⟩]
  | .one => [⟨[], .col 8, .constant⟩]
  | .total => [⟨[], .col 10, .constant⟩]
  | .rank => [⟨[.col 1], .col 11, .loose⟩]
  | .sub => [⟨[], .col 12, .constant⟩]
  | .corr => [⟨[.row], .col 13, .safe⟩, ⟨[.col 1], .col 13, .loose⟩]
  | _ => []

def allFacts (filter : Nat) (mode : Mode) (outs : List Out) : List Fact :=
  let base := [⟨[.col 0], .col 1, .safe⟩, ⟨[.col 0], .col 2, .safe⟩, ⟨[.col 0], .row, .safe⟩] ++ filterFacts filter
  match mode with
  | .group keys =>
    -- b determines b + 1, and MySQL accepts that. But MySQL does not go on from
    -- a derived b + 1 to the group, which a closure of the exports would do.
    base ++ (outs.filter (fun o => !(keys.contains o && o.id > 2))).flatMap outFacts
      ++ [⟨keys.map (.col ·.id), .group, .loose⟩]
  | _ => base ++ outs.flatMap outFacts

def valid (filter : Nat) (mode : Mode) (outs : List Out) : Bool :=
  match mode with
  | .group keys =>
    let fs := allFacts filter mode outs
    outs.all fun o => o != .window && o != .total && o != .rank && (o == .agg || keys.contains o ||
      reach [.loose, .constant, .safe] (fs.filter (·.rhs != .group)) (keys.map Out.id) o.id)
  | _ => !outs.contains .agg

def digit : Option Grade → String
  | none => "0" | some .loose => "1" | some .constant => "2" | some .safe => "3"

def pool : List Out := [.a, .b, .c, .succ, .coalesce, .sum, .window, .agg, .one]

def Out.name : Out → String
  | .a => "a" | .b => "b" | .c => "c" | .succ => "succ" | .coalesce => "coalesce" | .sum => "sum"
  | .window => "window" | .agg => "agg" | .one => "one" | .total => "total" | .rank => "rank" | .sub => "sub" | .corr => "corr"

def modes : List (String × Mode) :=
  [("plain", .plain), ("distinct", .distinct)] ++
  [[.a], [.b], [.b, .c], [.a, .b], [.succ], [.b, .succ]].map fun ks =>
    ("group " ++ " ".intercalate (ks.map Out.name), .group ks)

def triples : List (List Out) :=
  (List.range 9).flatMap fun i => (List.range 9).flatMap fun j => (List.range 9).filterMap fun k =>
    if i < j && j < k then some ([i, j, k].filterMap (pool[·]?)) else none

/-- Outputs with one value for all rows or all peers, beside two others. -/
def extra : List (List Out) :=
  [[.a, .b], [.a, .coalesce], [.b, .coalesce], [.b, .c], [.b, .one], [.b, .succ], [.c, .sum]].flatMap fun os =>
    [.total, .rank, .sub, .corr].map fun o => os ++ [o]

def Grade.level : Grade → Nat
  | .loose => 1 | .constant => 2 | .safe => 3

/-- Never NULL. For a merged table MySQL sees this of a and a literal only. -/
def filled : Out → Bool
  | .a | .coalesce | .one | .total | .rank => true
  | _ => false

/-- MySQL has no column to check in these when the table is merged. A constant
from WHERE is different: MySQL loses it below an outer join. -/
def free : Out → Bool
  | .one | .sub => true
  | _ => false

/-- MySQL stores a table with a window function, or with a subquery whose item
also reads this row. EXPLAIN shows it. -/
def stores : Out → Bool
  | .window | .total | .rank | .corr => true
  | _ => false

/-- A merged table exports minimal left sides only: a pair counts if neither
column suffices. A stored one also exports which rows are real. -/
def best (fs : List Fact) (stored : Bool) (side : List Out) (rhs : Out) : Option Grade :=
  if stored then export_ fs true (side.any filled) (side.map Out.id) rhs.id
  else if free rhs && side.any filled then some .safe
  else
    let grade := fun (cs : List Out) => export_ fs false (cs.any fun o => o == .a || o == .one) (cs.map Out.id) rhs.id
    match side.filterMap fun o => grade [o] with
    | [] => grade side
    | g :: gs => some (gs.foldl (fun x y => if x.level < y.level then y else x) g)

/-- Left sides: each output, then each pair. One digit for every output. -/
def line (f : Nat) (label : String) (mode : Mode) (outs : List Out) : String :=
  let stored := mode != .plain || outs.any stores
  let sides := outs.map ([·]) ++ outs.map fun o => outs.filter (· != o)
  let row := fun (side : List Out) =>
    "".intercalate (outs.map fun r =>
      if side.contains r then "-" else digit (best (allFacts f mode outs) stored side r))
  s!"{f}\t{label}\t{" ".intercalate (outs.map Out.name)}\t{" ".intercalate (sides.map row)}"

def table : List String :=
  (List.range 3).flatMap fun f => modes.flatMap fun (label, mode) =>
    ((triples ++ extra).filter (valid f mode)).map (line f label mode)

end OutputDependencies
