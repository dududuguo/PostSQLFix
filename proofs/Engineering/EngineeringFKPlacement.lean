import Contracts.Lookup
import ScopeCTE.Scope

/-!
A declared INNER path can be attached before an existing LEFT suffix
when both branches depend only on the same visible prefix. We compare
two placements of the same repair. The input with a missing column has
no result bag. This does not assert preservation by an INNER JOIN itself.

One prefix occurrence may produce zero, one or many matches on either
branch. The LEFT branch uses the frozen null extension, so even a missing
match produces one occurrence. The result order can change. The theorem
covers a common row-local filter/projection, not an order-sensitive LIMIT.
-/
set_option autoImplicit false
namespace EngineeringFKPlacement
open PostSQLFix.Contracts.Lookup PostSQLFix.ScopeCTE.Scope

variable {L R K F S Z : Type}

private theorem distribute (ys : List S) (f g : S → List Z) :
    (ys.flatMap f ++ ys.flatMap g).Perm (ys.flatMap fun y => f y ++ g y) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    apply List.Perm.append_left
    have swap : (ys.flatMap f ++ g y ++ ys.flatMap g).Perm
        (g y ++ ys.flatMap f ++ ys.flatMap g) :=
      List.perm_append_comm.append_right _
    simp only [List.append_assoc] at swap
    exact swap.trans (ih.append_left _)

private theorem cross (xs : List F) (ys : List S) (emit : F → S → List Z) :
    (xs.flatMap fun x => ys.flatMap (emit x)).Perm
      (ys.flatMap fun y => xs.flatMap fun x => emit x y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (distribute ys (emit x) _)

/-- `path` may contain multiple FK hops. The crossed suffix is evaluated
    from the prefix row alone, including any dependencies internal to it.
    In particular neither branch may see the other's fresh roles. -/
theorem independent (rows : List L) (path : L → List F) (tailRows : L → List S)
    (emit : L → F → S → List Z) :
    (rows.flatMap fun l => (path l).flatMap fun f =>
      (tailRows l).flatMap (emit l f)).Perm
    (rows.flatMap fun l => (tailRows l).flatMap fun s =>
      (path l).flatMap fun f => emit l f s) :=
  List.Perm.flatMap_left rows fun l _ => cross (path l) (tailRows l) (emit l)

/-- Ordinary equality under the frozen SQL NULL convention. Here the late
    placement takes its anchor from the left component of the actual
    LEFT JOIN output. -/
theorem before_left [DecidableEq K] (rows : List L) (right : List R)
    (lk : L → Option K) (rk : R → Option K) (path : L → List F)
    (emit : L → F → Option R → List Z) :
    (rows.flatMap fun l => (path l).flatMap fun f =>
      (leftJoin lk rk [l] right).flatMap fun p => emit p.1 f p.2).Perm
    ((leftJoin lk rk rows right).flatMap fun p =>
      (path p.1).flatMap fun f => emit p.1 f p.2) := by
  simp only [leftJoin, List.flatMap_singleton, List.flatMap_assoc]
  apply List.Perm.flatMap_left
  intro l _
  cases matching rk right (lk l) with
  | nil => simp [extend]
  | cons r rs =>
    simp only [extend, List.flatMap_map]
    exact cross (path l) (r :: rs) (fun f s => emit l f (some s))

/-- Right-only conjuncts belong inside ON. Filter before extending so
    an input matching a key but failing all additional tests is retained. -/
theorem right_residual [DecidableEq K] (rs : List R) (rk : R → Option K)
    (lk : Option K) (keep : R → Bool) :
    matching rk (rs.filter keep) lk =
      rs.filter (fun r => hit lk (rk r) && keep r) := by
  simp only [matching, List.filter_filter]

/-- Inserting fresh binders at any position preserves resolution of
    a protected qualified use, even if it occurs in a nested subquery. -/
theorem qualified_stable (inner outer : Context) (pre extra post : Block)
    (a c : String) (fresh : hits extra a = []) :
    resolve a c (inner ++ (pre ++ extra ++ post) :: outer) =
      resolve a c (inner ++ (pre ++ post) :: outer) := by
  induction inner with
  | nil =>
    have e : hits (pre ++ extra ++ post) a = hits (pre ++ post) a := by
      simp only [hits, List.filter_append] at fresh ⊢
      rw [fresh, List.append_nil]
    simp only [List.nil_append, resolve, e]
  | cons b bs ih =>
    simp only [List.cons_append, resolve, ih]

/-- A later anchor is not available before its LEFT source. Replacing
    a NULL-extended anchor by the prefix key changes multiplicity. -/
theorem late_anchor_counterexample :
    let x : Option Nat := some 1
    let fk := [x]
    let old := leftJoin id id [x] ([] : List (Option Nat))
    (old.flatMap fun p => matching id fk p.2.join) = [] ∧
    (old.flatMap fun p => matching id fk p.1) = [x] := by decide

/-- Without the freshness check, a new role can capture a correlated use. -/
theorem capture_counterexample :
    let outer : Block := [("y", ⟨9, ["a"]⟩)]
    let added : Block := [("y", ⟨1, ["a","c"]⟩)]
    resolve "y" "a" [[], outer] = .bound 9 "a" ∧
    resolve "y" "a" [added, outer] = .bound 1 "a" := by decide

/-! RIGHT JOIN reverses the preserved side. A missing left occurrence
    survives when the FK path is attached before, but not after. -/
theorem right_counterexample :
    let xs : List (Option Nat) := [some 1]
    let zs : List (Option Nat) := [some 2]
    let withFK := xs.flatMap fun x => matching id xs x
    (leftJoin id id zs withFK).length = 1 ∧
    ((leftJoin id id zs xs).flatMap fun p => matching id xs p.2.join).length = 0 := by
  decide

/-! Executable fragment of repair.fk_frame. The occurrences are typed
    inputs, not SQL tokenization. Original JOINs are in a single chain.
    The catalog is t(a,b), u(a,c), v(a,d), w(a,kind,name), with declared
    t.a → u.a → v.a. The error is one qualified .c or .d on a t role. -/

inductive Term where
  | col (role field : String)
  | lit (sql : String)
  | other (sql : String)
  deriving DecidableEq, Repr

def Term.sql : Term → String
  | .col a c => a ++ "." ++ c
  | .lit s | .other s => s

inductive Atom where
  | eq (lhs rhs : Term)
  | incl (lhs : Term) (rhs : List Term)
  | other (sql : String)
  deriving DecidableEq, Repr

def Atom.sql : Atom → String
  | .eq p q => p.sql ++ "=" ++ q.sql
  | .incl p qs => p.sql ++ " IN (" ++ String.intercalate "," (qs.map Term.sql) ++ ")"
  | .other s => s

structure Edge where
  role : String
  onParts : List Atom
  table : String := "w"
  mode : String := "LEFT JOIN"
  deriving DecidableEq, Repr

def Edge.sql (j : Edge) :=
  " " ++ j.mode ++ " " ++ j.table ++ " " ++ j.role ++
    " ON " ++ String.intercalate " AND " (j.onParts.map Atom.sql)

def Edge.inner (j : Edge) := j.mode == "JOIN" || j.mode == "INNER JOIN"

def oldMovable (j : Edge) :=
  j.inner && match j.onParts with | [.eq _ _] => true | _ => false

/-- Split a conjunction into prefix-to-right equalities and residuals
    that filter only the old right table, before null extension. -/
def joinsRoles (visible : List String) (r : String) : Atom → Bool
  | .eq (.col x _) (.col y _) =>
    (visible.contains x && y == r) || (visible.contains y && x == r)
  | _ => false

def rightFilter (r : String) : Atom → Bool
  | .eq (.col x _) (.lit _) | .eq (.lit _) (.col x _) => x == r
  | .incl (.col x _) vs =>
    x == r && !vs.isEmpty && vs.all (fun t => match t with | .lit _ => true | _ => false)
  | _ => false

def leftMovable (visible : List String) (j : Edge) : Bool :=
  let key := joinsRoles visible j.role
  (j.mode == "LEFT JOIN" || j.mode == "LEFT OUTER JOIN") &&
    !visible.contains j.role && j.onParts.any key &&
    j.onParts.all fun p => key p || rightFilter j.role p

def movable (extended : Bool) (visible : List String) : List Edge → Bool
  | [] => true
  | j :: js => (oldMovable j || (extended && leftMovable visible j)) &&
               movable extended (j.role :: visible) js

theorem left_requires_key (visible : List String) (j : Edge)
    (h : leftMovable visible j = true) :
    (∃ p ∈ j.onParts, joinsRoles visible j.role p = true) ∧
    (∀ p ∈ j.onParts, joinsRoles visible j.role p = true ∨ rightFilter j.role p = true) := by
  simp only [leftMovable, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true] at h
  exact ⟨h.1.2, h.2⟩

theorem keeps_legacy (visible : List String) (js : List Edge)
    (h : movable false visible js = true) : movable true visible js = true := by
  induction js generalizing visible with
  | nil => rfl
  | cons j js ih =>
    simp [movable] at h
    simp [movable, h.1, ih _ h.2]

theorem new_suffix_crosses_left (visible : List String) (js : List Edge)
    (old : movable false visible js = false) (ok : movable true visible js = true) :
    ∃ j ∈ js, j.mode = "LEFT JOIN" ∨ j.mode = "LEFT OUTER JOIN" := by
  induction js generalizing visible with
  | nil => contradiction
  | cons j js ih =>
    simp [movable] at ok old
    by_cases k : oldMovable j = true
    · obtain ⟨j', h, key⟩ := ih _ (old k) ok.2
      exact ⟨j', List.mem_cons_of_mem _ h, key⟩
    · have h := ok.1.resolve_left k
      simp only [leftMovable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      exact ⟨j, List.mem_cons_self, h.1.1.1⟩

def key (x y : String) := Atom.eq (.col x "a") (.col y "a")
def z : Edge := { role := "z", onParts := [key "x" "z"] }
def y : Edge := { role := "y", table := "u", mode := "JOIN", onParts := [key "x" "y"] }
def second : Edge := { role := "r", table := "v", mode := "JOIN", onParts := [key "y" "r"] }
def kind := Atom.eq (.col "z" "kind") (.lit "'sale'")
def names := Atom.incl (.col "z" "name") [.lit "'A'", .lit "'B'"]
def filtered := { z with onParts := z.onParts ++ [kind,names] }

def exactHop (anchor table : String) (j : Edge) : Bool :=
  j.inner && j.table == table &&
    decide (j.onParts = [key anchor j.role] ∨ j.onParts = [key j.role anchor])

def listed (anchor col : String) (hops : List Edge) : Option String :=
  match hops with
  | [a] => if col == "c" && exactHop anchor "u" a then some a.role else none
  | [a,b] => if col == "d" && exactHop anchor "u" a && exactHop a.role "v" b
    then some b.role else none
  | _ => none

structure Case where
  label : String
  terminal : Bool := true
  old : List Edge := [z]
  pos : Nat := 0
  hops : List Edge := [y]
  anchor : String := "x"
  col : String := "c"
  dest : String := "y"
  kept : Option (List Edge) := none
  test : String := "x.b>0"
  newTest : Option String := none
  cte : Bool := false
  deriving Repr

def Case.namesBefore (q : Case) := "x" :: (q.old.take q.pos).map Edge.role

def Case.placement (q : Case) (extended : Bool) : Bool :=
  q.pos == q.old.length || (q.terminal && movable extended q.namesBefore (q.old.drop q.pos))

def Case.check (q : Case) (extended : Bool) : Bool :=
  q.pos ≤ q.old.length && q.placement extended && q.namesBefore.contains q.anchor &&
  decide (("x" :: (q.old ++ q.hops).map Edge.role).Nodup) &&
  listed q.anchor q.col q.hops == some q.dest &&
  decide (q.kept.getD q.old = q.old) && q.newTest.getD q.test == q.test

theorem no_active_shift (q : Case) (ok : q.check true = true) (live : q.terminal = false) :
    q.pos = q.old.length := by
  simp [Case.check, Case.placement, live] at ok
  exact ok.1.1.1.1.1.2

theorem preserve_nodes (q : Case) (ok : q.check true = true) :
    q.kept.getD q.old = q.old ∧ q.newTest.getD q.test = q.test ∧
    q.anchor ∈ q.namesBefore ∧ ("x" :: (q.old ++ q.hops).map Edge.role).Nodup := by
  simp only [Case.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.contains_iff_mem] at ok
  exact ⟨ok.1.2, ok.2, ok.1.1.1.1.2, ok.1.1.1.2⟩

def Case.query (q : Case) (dest : String) (js : List Edge) (test : String) : String :=
  let stmt := "SELECT " ++ dest ++ "." ++ q.col ++ " AS val,x.b AS base_b,z.a AS old_a" ++
    " FROM t x" ++ String.join (js.map Edge.sql) ++ " WHERE " ++ test
  if q.cte then "WITH q AS (" ++ stmt ++ ") SELECT q.val,q.base_b,q.old_a FROM q" else stmt

def Case.render (q : Case) : String :=
  let kept := q.kept.getD q.old
  let proposed := kept.take q.pos ++ q.hops ++ kept.drop q.pos
  let atEnd := if q.check true && q.pos < q.old.length then
    q.query q.dest (q.old ++ q.hops) q.test else "-"
  let bit := fun b : Bool => if b then "1" else "0"
  String.intercalate "\t" [q.label, bit q.terminal, bit (q.check false), bit (q.check true),
    q.query q.anchor q.old q.test, q.query q.dest proposed (q.newTest.getD q.test), atEnd]

def fixtures : List Case :=
  let pair := key "x" "z"
  let sale := Term.lit "'sale'"
  let j := { z with mode := "INNER JOIN" }
  let sibling := { z with table := "t" }
  let afterZ : Edge := { role := "s", onParts := [key "z" "s"] }
  let fromZ := { y with onParts := [key "z" "y"] }
  let onTest := fun label parts => ({label := label, old := [{z with onParts := parts}]} : Case)
  [ {label := "left"},
    {label := "left-outer", old := [{filtered with mode := "LEFT OUTER JOIN"}]},
    {label := "cte", old := [filtered], cte := true},
    {label := "swapped-path", hops := [{y with mode := "INNER JOIN", onParts := [key "y" "x"]}]},
    {label := "path-two", col := "d", dest := "r", hops := [y,second], old := [sibling]},
    {label := "left-sequence", old := [filtered, afterZ]},
    {label := "inner-then-left", old := [j, afterZ]},
    {label := "left-then-inner", old := [filtered, {afterZ with mode := "JOIN"}]},
    {label := "middle", old := [filtered, afterZ], pos := 1},
    {label := "before-self-join", old := [sibling]},
    {label := "after-anchor", old := [sibling, afterZ], anchor := "z", hops := [fromZ], pos := 1},
    onTest "swapped-left" [key "z" "x"],
    onTest "right-filter" [pair,kind],
    onTest "right-filter-rev" [.eq sale (.col "z" "kind"),pair],
    onTest "right-list" [pair,names],
    onTest "right-both" [pair,kind,names],
    onTest "two-keys" [pair,.eq (.col "x" "b") (.col "z" "a")],
    {label := "inner-kept", old := [j]},
    {label := "suffix", pos := 1},
    {label := "suffix-live", pos := 1, terminal := false},
    {label := "before-anchor", old := [sibling], anchor := "z", hops := [fromZ]},
    {label := "wrong-anchor", old := [sibling], anchor := "z"},
    {label := "live", terminal := false},
    {label := "inner-live", old := [j], terminal := false},
    {label := "middle-live", old := [filtered, afterZ], pos := 1, terminal := false},
    {label := "right", old := [{z with mode := "RIGHT JOIN"}], test := "z.a>0"},
    {label := "path-left", hops := [{y with mode := "LEFT JOIN"}]},
    {label := "path-key", hops := [{y with onParts := [.eq (.col "x" "b") (.col "y" "a")]}]},
    {label := "path-extra", hops := [y,second]},
    {label := "path-capture", hops := [{y with role := "z", onParts := [pair]}], dest := "z"},
    {label := "changed-target", dest := "z"},
    {label := "changed-where", newTest := some "x.b>1"},
    {label := "changed-on", old := [filtered], kept := some [z]},
    {label := "changed-left", kept := some [j]},
    {label := "retargeted-on", kept := some [{z with onParts := [key "y" "z"]}]},
    {label := "swapped-suffix", old := [z,afterZ], kept := some [afterZ,z]},
    onTest "no-key" [kind,names],
    onTest "no-cross-key" [.eq (.col "z" "name") (.col "z" "kind"),kind],
    onTest "left-constant" [pair,.eq (.col "x" "b") (.lit "2")],
    onTest "in-column" [pair,.incl (.col "z" "a") [.lit "2", .col "x" "b"]],
    onTest "function" [pair,.eq (.other "UPPER(z.kind)") sale],
    onTest "subquery" [pair,.other "z.kind IN (SELECT 'sale')"],
    onTest "bare" [pair,.eq (.other "kind") sale],
    onTest "or" [pair,.other "(z.kind='sale' OR z.kind='refund')"],
    onTest "non-equality" [pair,.other "z.a>1"] ]

theorem empty_in_rejected : rightFilter "z" (.incl (.col "z" "name") []) = false := by decide

#guard fixtures.length == 45
#guard (fixtures.filter fun q => q.check true && !q.check false).length == 17
#guard fixtures.all fun q => !q.check false || q.check true

/-- name, terminal, old frame, new frame, input, candidate, append alternative.
    '-' means there is no independent placement to compare. -/
def dump : IO Unit := fixtures.forM fun q => IO.println q.render

end EngineeringFKPlacement
