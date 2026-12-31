import Mathlib.Data.Finset.Card

/-!
An executable projection of validation/mysql_grouping.py::group_inputs.
Inputs are one parsed MySQL SELECT block, normalized ASCII names and verified
catalog keys. A role is the local name of an occurrence, even in a self-join.
The closure operates on pairs (role,column). Its fixed-point and leastness
properties hold for arbitrary rules. The translation from SQL predicates to
rules below is tested on a finite fragment. No SQL denotational claim is made.
-/
set_option autoImplicit false
namespace EngineeringGrouping

structure Ref where
  role : String
  col : String
  deriving Repr, DecidableEq

abbrev Known := Finset Ref

/-- An equality contributes a rule in each direction. A complete determinant
contributes one rule writing all columns in its own role. Constants seed the
initial set, and no empty determinant is generated. -/
structure Rule where
  needs : Known
  adds : Known
  deriving DecidableEq

def fire (s : Known) (r : Rule) : Known :=
  if r.needs ⊆ s then s ∪ r.adds else s

def pass (rs : List Rule) (s : Known) : Known := rs.foldl fire s

def Closed (rs : List Rule) (u : Known) : Prop :=
  ∀ r ∈ rs, r.needs ⊆ u → r.adds ⊆ u

/-- `runPasses` follows the size-based stopping criterion in the Python loop. -/
def runPasses (rs : List Rule) : Nat → Known → Known
  | 0, s => s
  | n+1, s =>
    let t := pass rs s
    if t.card = s.card then s else runPasses rs n t

def outputs : List Rule → Known
  | [] => ∅
  | r :: rs => r.adds ∪ outputs rs

def ceiling (rs : List Rule) (s : Known) : Known := s ∪ outputs rs

def closure (rs : List Rule) (s : Known) : Known :=
  runPasses rs ((ceiling rs s).card + 1) s

theorem grows (r : Rule) (s : Known) : s ⊆ fire s r := by
  unfold fire
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

theorem passGrows (rs : List Rule) (s : Known) : s ⊆ pass rs s := by
  induction rs generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons r rs ih => exact Finset.Subset.trans (grows r s) (ih _)

theorem passBound {rs : List Rule} {s u : Known} (hu : Closed rs u)
    (h : s ⊆ u) : pass rs s ⊆ u := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih =>
    apply ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    unfold fire
    split
    · rename_i hr
      exact Finset.union_subset h (hu r List.mem_cons_self (Finset.Subset.trans hr h))
    · exact h

theorem fixedClosed (rs : List Rule) (s : Known) (h : pass rs s = s) :
    Closed rs s := by
  induction rs with
  | nil => simp [Closed]
  | cons r rs ih =>
    change pass rs (fire s r) = s at h
    have hr : fire s r = s := by
      apply Finset.Subset.antisymm _ (grows r s)
      have hp := passGrows rs (fire s r)
      rwa [h] at hp
    rw [hr] at h
    intro x hx hx'
    rcases List.mem_cons.mp hx with rfl | htail
    · rw [← hr]
      simp only [fire, if_pos hx']
      exact Finset.subset_union_right
    · exact ih h x htail hx'

theorem runBounds (rs : List Rule) (n : Nat) (s u : Known) (hu : Closed rs u)
    (hs : s ⊆ u) : s ⊆ runPasses rs n s ∧ runPasses rs n s ⊆ u := by
  induction n generalizing s with
  | zero => exact ⟨Finset.Subset.refl _,hs⟩
  | succ n ih =>
    simp only [runPasses]
    split
    · exact ⟨Finset.Subset.refl _,hs⟩
    · obtain ⟨a,b⟩ := ih _ (passBound hu hs)
      exact ⟨Finset.Subset.trans (passGrows rs s) a,b⟩

theorem runStable (rs : List Rule) (n : Nat) (s u : Known) (hu : Closed rs u)
    (hs : s ⊆ u) (budget : u.card < s.card + n) :
    Closed rs (runPasses rs n s) := by
  induction n generalizing s with
  | zero =>
    have := Finset.card_le_card hs
    omega
  | succ n ih =>
    simp only [runPasses]
    split
    · rename_i eq
      apply fixedClosed
      exact (Finset.eq_of_subset_of_card_le (passGrows rs s) (le_of_eq eq)).symm
    · rename_i ne
      apply ih _ (passBound hu hs)
      have := Finset.card_le_card (passGrows rs s)
      omega

theorem ceilingClosed (rs : List Rule) (s : Known) : Closed rs (ceiling rs s) := by
  intro r hr hneed x hx
  clear hneed
  apply Finset.mem_union_right
  induction rs with
  | nil => simp at hr
  | cons y ys ih =>
    rcases List.mem_cons.mp hr with rfl | ht
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (ih ht)

/-- The numeric bound is sufficient for saturation, including long chains. -/
theorem exactClosure (rs : List Rule) (s : Known) :
    s ⊆ closure rs s ∧ Closed rs (closure rs s) ∧
    ∀ u, Closed rs u → s ⊆ u → closure rs s ⊆ u := by
  let cap := ceiling rs s
  have hs : s ⊆ cap := Finset.subset_union_left
  have hu : Closed rs cap := ceilingClosed rs s
  refine ⟨(runBounds rs _ s cap hu hs).1, runStable rs _ s cap hu hs ?_, ?_⟩
  · unfold cap
    omega
  · exact fun u h hs' => (runBounds rs _ s u h hs').2

theorem orderIndependent (rs ts : List Rule) (s : Known) (h : rs.Perm ts) :
    closure rs s = closure ts s := by
  obtain ⟨a,b,c⟩ := exactClosure rs s
  obtain ⟨d,e,f⟩ := exactClosure ts s
  exact Finset.Subset.antisymm (c _ (fun r hr => e r (h.mem_iff.mp hr)) d)
                              (f _ (fun r hr => b r (h.mem_iff.mpr hr)) a)

/-! SQL construction and dependency extraction. -/

structure Source where
  table : String
  role : String
  names : List String
  keys : List (List String)
  complete : Bool := true
  deriving Repr, DecidableEq

def t (a : String) : Source := ⟨"t",a,["id","a","b"],[["id"]],true⟩
def u (a : String) : Source := ⟨"u",a,["a","b","c"],[["a","b"]],true⟩
def v (a : String) : Source := ⟨"v",a,["id","a","b"],[],false⟩

def ref (a c : String) : Ref := ⟨a,c⟩
def Ref.sql (r : Ref) : String := if r.role.isEmpty then r.col else r.role ++ "." ++ r.col

/-- `group_inputs.resolve`: an unqualified reference requires exactly one owner. -/
def resolve (sources : List Source) (r : Ref) : Option Ref :=
  let owners := sources.filter fun s =>
    (r.role.isEmpty || s.role == r.role) && s.names.contains r.col.toLower
  match owners with
  | [s] => some ⟨s.role,r.col.toLower⟩
  | _ => none

def Source.rules (s : Source) : List Rule :=
  (s.keys.filter (fun k => !k.isEmpty)).map fun k =>
    ⟨(k.map (ref s.role)).toFinset,(s.names.map (ref s.role)).toFinset⟩

inductive Pred where
  | equal (x y : Ref)
  | constant (x : Ref) (reverseOrder : Bool := false)
  | singleton (x : Ref)
  | interval (x : Ref)
  | choice (x : Ref)
  deriving Repr, DecidableEq

def Pred.sql : Pred → String
  | .equal x y => x.sql ++ "=" ++ y.sql
  | .constant x false => x.sql ++ "=1"
  | .constant x true => "1=" ++ x.sql
  | .singleton x => x.sql ++ " IN (1)"
  | .interval x => x.sql ++ ">1"
  | .choice x => "(" ++ x.sql ++ "=1 OR " ++ x.sql ++ "=2)"

def Pred.refs : Pred → List Ref
  | .equal x y => [x,y]
  | .constant x _ | .singleton x | .interval x | .choice x => [x]

structure Facts where
  seed : Known
  rules : List Rule
  complete : Bool

def collect (sources : List Source) (f : Facts) : Pred → Facts
  | .equal x y =>
    match resolve sources x, resolve sources y with
    | some a, some b =>
      {f with rules := ⟨{a},{b}⟩ :: ⟨{b},{a}⟩ :: f.rules}
    | _, _ => {f with complete := false}
  | .constant x _ | .singleton x =>
    match resolve sources x with
    | some a => {f with seed := insert a f.seed}
    | none => {f with complete := false}
  | .interval _ => f
  | .choice _ => {f with complete := false}

def joinSQL (xs : List String) : String := String.intercalate ", " xs
def groupSQL (ks : List Ref) : String :=
  if ks.isEmpty then "" else " GROUP BY " ++ joinSQL (ks.map Ref.sql)

inductive Export where
  | direct (key label : String)
  | changed (key label : String)
  | count (label : String)
  deriving Repr, DecidableEq

def Export.label : Export → String
  | .direct _ s | .changed _ s | .count s => s

def Export.sql : Export → String
  | .direct x s => "src." ++ x ++ " AS " ++ s
  | .changed x s => "src." ++ x ++ " + 1 AS " ++ s
  | .count s => "COUNT(*) AS " ++ s

structure Grouped where
  group : List String
  items : List Export
  declared : List String := []
  rollup : Bool := false
  deriving Repr, DecidableEq

def Grouped.sql (c : Grouped) : String :=
  let names := if c.declared.isEmpty then "" else "(" ++ joinSQL c.declared ++ ")"
  "WITH q" ++ names ++ " AS (SELECT " ++ joinSQL (c.items.map Export.sql) ++
    " FROM t AS src" ++ groupSQL (c.group.map (ref "src")) ++
    (if c.rollup then " WITH ROLLUP" else "") ++ ") "

def Grouped.labels (c : Grouped) : List String :=
  (if c.declared.isEmpty then c.items.map Export.label else c.declared).map String.toLower

def Grouped.exportedKey (c : Grouped) (k : String) : Option String :=
  let hits := (c.items.zip c.labels).filterMap fun (item,label) =>
    match item with
    | .direct x _ => if x.toLower == k.toLower then some label else none
    | _ => none
  match hits with
  | [label] => some label
  | _ => none

/-- Incomplete metadata is intentional. We have a sufficient determinant
for this grouped relation but no basis for an exhaustive list of all keys. -/
def Grouped.source (c : Grouped) : Option Source := do
  if c.rollup || c.group.isEmpty || c.labels.length != c.items.length ||
      c.labels.contains "" || c.labels.eraseDups.length != c.labels.length ||
      !c.group.all (fun x => (t "src").names.contains x.toLower) then none
  else
    let keys ← c.group.mapM c.exportedKey
    pure ⟨"q","d",c.labels,[keys],false⟩

structure Join where
  rhs : Source
  test : Pred
  outer : Bool := false
  deriving Repr, DecidableEq

def Join.sql (j : Join) : String :=
  (if j.outer then " LEFT JOIN " else " JOIN ") ++ j.rhs.table ++ " AS " ++
    j.rhs.role ++ " ON " ++ j.test.sql

structure Query where
  src : Source
  joins : List Join := []
  filters : List Pred := []
  group : List Ref := []
  rollup : Bool := false
  probe : Ref
  cte : Option Grouped := none
  deriving Repr, DecidableEq

def Query.sql (q : Query) : String :=
  (q.cte.map Grouped.sql).getD "" ++ "SELECT " ++ q.probe.sql ++
    ", COUNT(*) FROM " ++ q.src.table ++ " AS " ++ q.src.role ++
    String.join (q.joins.map Join.sql) ++
    (if q.filters.isEmpty then "" else " WHERE " ++ String.intercalate " AND " (q.filters.map Pred.sql)) ++
    groupSQL q.group ++ (if q.rollup then " WITH ROLLUP" else "")

def visible (known : List Source) : List Join → Bool
  | [] => true
  | j :: rest =>
    let here := known ++ [j.rhs]
    j.test.refs.all (fun r => (resolve here r).isSome) && visible here rest

/-- Resolve unqualified names against the prefix before a later self join
can introduce an unrelated occurrence with a column of the same name. -/
def collectJoins (visibleSoFar : List Source) (facts : Facts) : List Join → Facts
  | [] => facts
  | j :: rest =>
    let here := visibleSoFar ++ [j.rhs]
    collectJoins here (collect here facts j.test) rest

structure Diagnosis where
  determined : Known
  complete : Bool

/-- `checked = false` models the pre-change analyzer. It knows only catalog
tables and resolves ON against all sources, including later joins. -/
def groupInputs (checked : Bool) (q : Query) : Option Diagnosis := do
  let base ← match q.cte with
    | none => some q.src
    | some c => if checked then c.source else none
  let sources := base :: q.joins.map Join.rhs
  let roles := sources.map Source.role
  if q.rollup || q.joins.any Join.outer || roles.eraseDups.length != roles.length ||
      (checked && !visible [base] q.joins) then none
  else
    let ks ← q.group.mapM (resolve sources)
    let f : Facts := ⟨ks.toFinset, [], sources.all Source.complete⟩
    let fromJoins := if checked then collectJoins [base] f q.joins
                     else (q.joins.map Join.test).foldl (collect sources) f
    let facts := q.filters.foldl (collect sources) fromJoins
    pure ⟨closure (facts.rules ++ sources.flatMap Source.rules) facts.seed, facts.complete⟩

def verdict (checked : Bool) (q : Query) : String :=
  match groupInputs checked q with
  | none => "defer"
  | some result =>
    if q.probe ∈ result.determined then "known"
    else if result.complete then "unknown" else "incomplete"

/-! The corpus uses catalog t(id,a,b) PK(id), u(a,b,c) with UNIQUE NOT NULL
(a,b), and v(id,a,b) with unknown key metadata. SQL names are normalized.
The probe is always a qualified input. Some negative controls (ON references
to future joins, invalid CTE declarations) must be deferred at this layer. -/

structure Case where
  sectionName : String
  reason : String
  query : Query

def singleCases : List Case :=
  let x := t "x"
  let a := ref "x" "a"
  let b := ref "x" "b"
  let k := ref "x" "id"
  let groups : List (List Ref) := [[],[a],[k],[ref "" "id"],[a,b],[a,k]]
  let filters : List (String × List Pred) :=
    [("group key only",[]),("literal",[.constant k]),("reversed literal",[.constant k true]),
     ("singleton IN",[.singleton k]),("range does not fix a value",[.interval k]),
     ("OR removes completeness",[.choice k]),
     ("equality and constant",[.equal a k,.constant a]),
     ("independent conjuncts",[.constant a,.choice k])]
  groups.flatMap fun group => filters.flatMap fun (reason, preds) =>
    [a,b].map fun probe =>
      ⟨"base",reason,{src := x, group := group, filters := preds, probe := probe}⟩

def compositeCases : List Case :=
  let a := ref "z" "a"
  let b := ref "z" "b"
  let groups : List (List Ref) := [[],[a],[b],[a,b],[ref "" "b"]]
  let filters : List (List Pred) :=
    [[],[.constant a],[.singleton b],[.constant a,.constant b],
     [.constant a,.equal a b],[.choice b],[.interval a,.singleton b]]
  groups.flatMap fun group => filters.map fun preds =>
    ⟨"base","composite unique determinant",
      {src := u "z",group := group,filters := preds,probe := ref "z" "c"}⟩

def joinCases : List Case :=
  let a := ref "x" "a"
  let k := ref "x" "id"
  let h := ref "y" "id"
  let b := ref "y" "b"
  let groups : List (List Ref) := [[],[k],[a],[h],[ref "" "id"]]
  let filters : List (List Pred) := [[],[.constant k],[.constant h],[.equal a b]]
  let pairs : List Pred := [.equal a h,.equal h a,.equal a (ref "y" "a"),.equal k h]
  groups.flatMap fun group => filters.flatMap fun preds => pairs.map fun pair =>
    ⟨"base","self join roles and equality orientation",
      {src := t "x",joins := [⟨t "y",pair,false⟩],group := group,filters := preds,probe := b}⟩

def chainCase : Query :=
  {src := t "x", joins :=
    [⟨t "y", .equal (ref "x" "a") (ref "y" "id"),false⟩,
     ⟨t "z", .equal (ref "y" "b") (ref "z" "id"),false⟩],
   group := [ref "x" "id"], probe := ref "z" "b"}

def futureCase : Query :=
  {chainCase with
    joins := [⟨t "y", .equal (ref "x" "a") (ref "z" "id"),false⟩,
              ⟨t "z", .equal (ref "z" "a") (ref "y" "id"),false⟩]
    probe := ref "y" "b"}

def boundaryCases : List Case :=
  let base : Query := {src := t "x", group := [ref "x" "id"],probe := ref "x" "b"}
  [⟨"base","three roles require multiple passes",chainCase⟩,
   ⟨"base","missing key metadata",{base with src := v "x"}⟩,
   ⟨"base","rollup on the consumer",{base with rollup := true}⟩,
   ⟨"base","outer join is outside this rule",
    {base with joins := [⟨t "y", .equal (ref "x" "a") (ref "y" "id"),true⟩]}⟩,
   ⟨"base","metadata gap across a join",
    {base with joins := [⟨v "y", .equal (ref "x" "a") (ref "y" "id"),false⟩], probe := ref "y" "b"}⟩,
   ⟨"on_scope","first ON refers to a later source",futureCase⟩]

def byTwo : Grouped :=
  {group := ["a","b"],items := [.direct "a" "ka", .direct "b" "kb", .count "n"]}

def consumer (c : Grouped) (keys : List String) (filters : List Pred := []) : Query :=
  {src := ⟨"q","d",[],[],false⟩,cte := some c,group := keys.map (ref "d"),
   filters := filters,probe := ref "d" "n"}

def cteCases : List Case :=
  let byOne : Grouped := {group := ["a"],items := [.direct "a" "ka", .count "n"]}
  let variants : List (String × Grouped) :=
    [("direct keys",byTwo),
     ("reordered exports",{byTwo with items := [.count "n", .direct "b" "kb",.direct "a" "ka"]}),
     ("explicit labels",{byTwo with
        items := [.direct "a" "k1",.direct "b" "k2",.count "cnt"]
        declared := ["ka","kb","n"]}),
     ("rollup invalidates grouped identity",{byTwo with rollup := true}),
     ("column expression cannot export the key",
       {byTwo with items := [.changed "a" "ka",.direct "b" "kb",.count "n"]})]
  let groups : List (List String) := [["ka"],["kb"],["ka","kb"],["kb","ka"]]
  let filters : List (List Pred) := [[],[.constant (ref "d" "ka")],[.singleton (ref "d" "kb")]]
  let standard := variants.flatMap fun (reason,c) =>
    groups.flatMap fun group => filters.map fun ps =>
      Case.mk "cte" reason (consumer c group ps)
  standard ++
    [⟨"cte","single key",consumer byOne ["ka"]⟩,
     ⟨"cte","one group key absent from projection",
        consumer {byTwo with items := [.direct "a" "ka",.count "n"]} ["ka"]⟩,
     ⟨"cte","duplicate output alias",
        consumer {byTwo with items := [.direct "a" "ka",.direct "b" "ka",.count "n"]} ["ka"]⟩,
     ⟨"cte","wrong declared width",consumer {byTwo with declared := ["ka","n"]} ["ka"]⟩]

def prefixCase (test : Pred) (literal : Bool) : Query :=
  {src := t "x",
   joins := [⟨u "y",test,false⟩, ⟨v "z",.equal (ref "z" "id") (ref "y" "b"),false⟩],
   group := if literal then [ref "y" "b"] else [ref "x" "id",ref "y" "b"],
   probe := if literal then ref "x" "b" else ref "y" "c"}

def prefixCases : List Case :=
  let k := ref "" "id"
  let a := ref "y" "a"
  [⟨"on_scope","later id must not shadow equality", prefixCase (.equal k a) false⟩,
   ⟨"on_scope","later id must not shadow reversed equality", prefixCase (.equal a k) false⟩,
   ⟨"on_scope","later id must not shadow constant", prefixCase (.constant k) true⟩]

def corpus := singleCases ++ compositeCases ++ joinCases ++ boundaryCases ++ cteCases ++ prefixCases

def dump : IO Unit :=
  for ex in corpus do
    let q := ex.query
    IO.println (String.intercalate "\t"
      [ex.sectionName,verdict false q,verdict true q,q.probe.sql,ex.reason,q.sql])

/-! Proof boundaries for one derived source, and executable SQL witnesses. -/

/-- For a sole grouped source whose export metadata supplies exactly one
determinant, an ungrouped aggregate output follows iff all exported keys
are known. The seed may include columns fixed by a conjunctive filter.
Other join equalities or other catalog keys require the general closure. -/
theorem soleDeterminant (keys exports seed : Known) (probe : Ref)
    (hp : probe ∈ exports) (hn : probe ∉ seed) :
    probe ∈ closure [⟨keys,exports⟩] seed ↔ keys ⊆ seed := by
  obtain ⟨hs,hclosed,hleast⟩ := exactClosure [⟨keys,exports⟩] seed
  constructor
  · intro h
    by_contra missing
    have closed : Closed [⟨keys,exports⟩] seed := by
      intro r hr hk
      have eq : r = ⟨keys,exports⟩ := List.mem_singleton.mp hr
      subst r
      exact False.elim (missing hk)
    exact hn (hleast seed closed (Finset.Subset.refl _) h)
  · intro hk
    exact hclosed ⟨keys,exports⟩ List.mem_cons_self (Finset.Subset.trans hk hs) hp

/-- Applying a key of a table occurrence cannot add columns in a different
role, even if both sources name the same physical table. -/
theorem roleSeparation {s : Source} {r : Rule} (h : r ∈ s.rules)
    (known : Known) (x : Ref) (hx : x.role ≠ s.role) :
    x ∈ fire known r ↔ x ∈ known := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  constructor
  · intro hmem
    unfold fire at hmem
    split at hmem
    · rcases Finset.mem_union.mp hmem with hv | hv
      · exact hv
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
        exact False.elim (hx rfl)
    · exact hmem
  · exact fun hmem => grows _ _ hmem

theorem hiddenRoleCounterexample :
    verdict false futureCase = "known" ∧ verdict true futureCase = "defer" := by
  decide +kernel

theorem groupedCounterexample :
    verdict false (consumer byTwo ["ka","kb"]) = "defer" ∧
    verdict true (consumer byTwo ["ka","kb"]) = "known" ∧
    verdict true (consumer byTwo ["ka"]) = "incomplete" ∧
    verdict true (consumer {byTwo with rollup := true} ["ka","kb"]) = "defer" := by
  decide +kernel

#guard verdict true chainCase == "known"
#guard verdict true (consumer byTwo ["kb"] [.constant (ref "d" "ka")]) == "known"
#guard verdict true (consumer byTwo ["kb"] [.choice (ref "d" "ka")]) == "incomplete"
#guard verdict true (consumer {byTwo with declared := ["k1","k2","n"]} ["k1","k2"]) == "known"
#guard verdict true (consumer {byTwo with declared := ["k1","k2","n"]} ["ka","kb"]) == "defer"
#guard verdict true (consumer {byTwo with declared := ["ka","ka","n"]} ["ka"]) == "defer"
#guard verdict true (consumer {byTwo with declared := ["ka","n"]} ["ka"]) == "defer"
theorem prefixCounterexample :
    verdict false (prefixCase (.equal (ref "" "id") (ref "y" "a")) false) = "incomplete" ∧
    verdict true (prefixCase (.equal (ref "" "id") (ref "y" "a")) false) = "known" := by
  decide +kernel

#guard prefixCases.all fun c => verdict false c.query == "incomplete" && verdict true c.query == "known"
#guard corpus.length == 284

/-! A separate observation for LEFT JOIN diagnostics. It grants no new
permissions to groupInputs. Rows carry normalized keys. A Boolean guard is
the truth test of a left-dependent extra ON conjunct (UNKNOWN also fails).
A surviving row displays the right key or SQL NULL on a miss. -/
namespace Outer

abbrev Key := Option Nat

structure Left where
  key : Key
  guard : Bool
  deriving Repr, DecidableEq

def hit (x y : Key) : Bool := x.isSome && x == y

def on (guarded : Bool) (l : Left) (r : Key) : Bool :=
  hit l.key r && (!guarded || l.guard)

def displayed (guarded : Bool) (l : Left) (rs : List Key) : List Key :=
  match rs.filter (on guarded l) with
  | [] => [none]
  | k :: ks => k :: ks

/-- For a pure equijoin, rows in one left-key group have the same right
matches. A guarded equijoin also has this property if the guard is itself
determined by the grouping key. -/
theorem sameMatches (g : Bool) (x y : Left) (rs : List Key)
    (hk : x.key = y.key) (hg : g = true → x.guard = y.guard) :
    displayed g x rs = displayed g y rs := by
  have he : on g x = on g y := by
    funext k
    cases g with
    | false => simp [on,hk]
    | true => simp [on,hk,hg rfl]
  simp [displayed,he]

theorem hitKey {g : Bool} {l : Left} {rs : List Key} {r : Key}
    (h : r ∈ rs.filter (on g l)) : r = l.key := by
  have hc := (List.mem_filter.mp h).2
  simp only [on,hit,Bool.and_eq_true,beq_iff_eq] at hc
  exact hc.1.2.symm

/-- Duplicate matches may multiply rows. They cannot change the normalized
right key displayed for a fixed left key under the stated guard premise. -/
theorem sameDisplayedKey (g : Bool) (x y : Left) (rs : List Key) (k k' : Key)
    (hk : x.key = y.key) (hg : g = true → x.guard = y.guard)
    (hx : k ∈ displayed g x rs) (hy : k' ∈ displayed g y rs) : k = k' := by
  rw [← sameMatches g x y rs hk hg] at hy
  unfold displayed at hx hy
  cases he : rs.filter (on g x) with
  | nil => simp [he] at hx hy; exact hx.trans hy.symm
  | cons r rr =>
    have h1 : k ∈ rs.filter (on g x) := by rw [he] at hx ⊢; exact hx
    have h2 : k' ∈ rs.filter (on g x) := by rw [he] at hy ⊢; exact hy
    exact (hitKey h1).trans (hitKey h2).symm

theorem directKey (x y : Left) (rs : List Key) (k k' : Key)
    (hk : x.key = y.key) (hx : k ∈ displayed false x rs) (hy : k' ∈ displayed false y rs) :
    k = k' :=
  sameDisplayedKey false x y rs k k' hk (by simp) hx hy

/-- Same left key. With an extra left-dependent ON condition one row
matches while the other is NULL-extended, even with a unique right key. -/
theorem guardedCounterexample :
    ∃ x y : Left, x.key = y.key ∧
      displayed true x [some 1] = [some 1] ∧ displayed true y [some 1] = [none] := by
  exact ⟨⟨some 1,true⟩,⟨some 1,false⟩,by decide⟩

/-- Reverse propagation is invalid because distinct unmatched inputs
collapse into the same group of displayed NULLs. -/
theorem noReverse :
    ∃ x y : Left, x.key ≠ y.key ∧
      displayed false x [some 1] = [none] ∧ displayed false y [some 1] = [none] := by
  exact ⟨⟨some 2,true⟩,⟨some 3,true⟩,by decide⟩

#guard displayed false ⟨none,true⟩ [none,none] == [none]
#guard displayed false ⟨some 2,false⟩ [some 2,none,some 2] == [some 2,some 2]
#guard displayed true ⟨some 2,false⟩ [some 2,none,some 2] == [none]

end Outer

end EngineeringGrouping
