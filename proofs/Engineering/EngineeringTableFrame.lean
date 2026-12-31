import Std

/-!
MySQL TABLE_NOT_FOUND branch of repair/frame.py before and after restricting
write permissions. One physical name, bad, was diagnosed. The SQL fixture
uses t(a,b), u(a,c), and an optional nonrecursive q. Within each SELECT the
old range variables are distinct. A use is local; no correlations, catalogs,
wildcards, or identifier case conversions are modeled.

Each verdict is only the frame decision with allow_restructure=True and
certified_lift=False. Analysis may still reject a missing column or lack
of progress. In particular, an unrelated invalid reference must not be
silently rewritten just because the table repair exposes it.
-/
set_option autoImplicit false
namespace EngineeringTableFrame

structure Source where
  table : String
  binder : String := ""
  deriving DecidableEq, Repr

structure Ref where
  owner : String
  attr : String
  deriving DecidableEq, Repr

inductive Expr where
  | col (ref : Ref)
  | lit (n : Nat)
  deriving DecidableEq, Repr

structure Link where
  source : Source
  left : Ref
  right : Ref
  outerJoin : Bool := false
  deriving DecidableEq, Repr

structure Block where
  cols : List Expr
  source : Source
  link : Option Link := none
  test : Option (Ref × Nat) := none
  deriving DecidableEq, Repr

structure Query where
  root : Block
  cte : Option Block := none
  deriving DecidableEq, Repr

def Source.name (s : Source) := if s.binder.isEmpty then s.table else s.binder
def Block.sources (b : Block) := b.source :: (b.link.toList.map Link.source)
def Query.blocks (q : Query) := q.root :: q.cte.toList

def Source.sql (s : Source) :=
  s.table ++ (if s.binder.isEmpty then "" else " AS " ++ s.binder)
def Ref.sql (r : Ref) :=
  (if r.owner.isEmpty then "" else r.owner ++ ".") ++ r.attr
def Expr.sql : Expr → String
  | .col c => c.sql
  | .lit n => toString n
def Link.sql (l : Link) :=
  (if l.outerJoin then " LEFT JOIN " else " JOIN ") ++ l.source.sql ++
    " ON " ++ l.left.sql ++ "=" ++ l.right.sql
def Block.sql (b : Block) :=
  "SELECT " ++ String.intercalate "," (b.cols.map Expr.sql) ++
    " FROM " ++ b.source.sql ++ (b.link.map Link.sql).getD "" ++
    (b.test.map (fun p => " WHERE " ++ p.1.sql ++ ">" ++ toString p.2)).getD ""
def Query.sql (q : Query) :=
  (q.cte.map (fun b => "WITH q AS (" ++ b.sql ++ ") ")).getD "" ++ q.root.sql

/-- A single old JOIN was searched as a subsequence of the new JOIN
list. With at most one JOIN in this fragment, any existing JOIN must
match as a whole. A new JOIN is allowed when there was none. -/
def legacyBlock (b a : Block) : Bool :=
  b.cols.length == a.cols.length && decide (b.test = a.test) &&
    (b.link.isNone || decide (b.link = a.link))

/-- Old _extract_tables checked only immediate sources. The old generic
branch compared widths, not projection contents, for TABLE_NOT_FOUND. -/
def legacy (b a : Query) : Bool :=
  let targets := a.root.sources.map Source.table
  b.root.sources.all (fun s => s.table == "bad" || targets.contains s.table) &&
  b.blocks.length == a.blocks.length &&
  (b.blocks.zip a.blocks).all (fun p => legacyBlock p.1 p.2)

/-- Repair all occurrences of the diagnosed physical name with one
catalog table. An explicit binder is never a writable position. For
an unaliased source, either preserve the old name by adding AS bad, or
transport every referring qualifier to the replacement. -/
structure Plan where
  target : String
  preserveName : Bool
  deriving DecidableEq, Repr

def replaceSource (p : Plan) (s : Source) : Source :=
  if s.table = "bad" then
    ⟨p.target, if s.binder.isEmpty && p.preserveName then "bad" else s.binder⟩
  else s

def updateRef (p : Plan) (b : Block) (r : Ref) : Ref :=
  if !p.preserveName && r.owner == "bad" &&
      b.sources.any (fun s => s.table == "bad" && s.binder.isEmpty)
  then {r with owner := p.target} else r

def applyBlock (p : Plan) (b : Block) : Block :=
  let change := updateRef p b
  { source := replaceSource p b.source
    cols := b.cols.map fun
      | .col r => .col (change r)
      | .lit n => .lit n
    link := b.link.map (fun l =>
      {l with source := replaceSource p l.source, left := change l.left, right := change l.right})
    test := b.test.map (fun t => (change t.1, t.2)) }

def applyPlan (p : Plan) (q : Query) : Query :=
  ⟨applyBlock p q.root, q.cte.map (applyBlock p)⟩

def candidates : List Plan :=
  [⟨"t",false⟩,⟨"u",false⟩,⟨"t",true⟩,⟨"u",true⟩]

def safe (b a : Query) : Bool :=
  b.blocks.any (fun block => block.sources.any (fun s => s.table == "bad")) &&
  a.blocks.all (fun block => decide (block.sources.map Source.name).Nodup) &&
  candidates.any (fun p => decide (applyPlan p b = a))

def Authorized (b a : Query) : Prop :=
  (∃ x ∈ b.blocks, ∃ t ∈ x.sources, t.table = "bad") ∧
  (∀ x ∈ a.blocks, (x.sources.map Source.name).Nodup) ∧
  ∃ p, (p.target = "t" ∨ p.target = "u") ∧ applyPlan p b = a

theorem candidate_exact (p : Plan) :
    p ∈ candidates ↔ p.target = "t" ∨ p.target = "u" := by
  rcases p with ⟨s,mode⟩
  cases mode <;> simp [candidates]

theorem safe_exact (b a : Query) : safe b a = true ↔ Authorized b a := by
  simp [safe, Authorized, List.any_eq_true, List.all_eq_true, candidate_exact, and_assoc]

theorem columns_preserved (p : Plan) (b : Block) :
    (applyBlock p b).cols.map (fun | .col c => Expr.col ⟨"",c.attr⟩ | .lit n => .lit n) =
    b.cols.map (fun | .col c => Expr.col ⟨"",c.attr⟩ | .lit n => .lit n) := by
  simp only [applyBlock, List.map_map]
  apply List.map_congr_left
  intro e _
  cases e with
  | col r => simp [Function.comp, updateRef]; split <;> rfl
  | lit n => rfl

theorem shape_preserved (p : Plan) (b : Block) :
    (applyBlock p b).link.map Link.outerJoin = b.link.map Link.outerJoin ∧
    (applyBlock p b).test.map Prod.snd = b.test.map Prod.snd := by
  cases h : b.link <;> cases k : b.test <;> simp [applyBlock, h, k]

theorem source_effect (p : Plan) (b : Block) :
    (applyBlock p b).sources = b.sources.map (replaceSource p) := by
  cases h : b.link <;> simp [Block.sources, applyBlock, h]

theorem unique_replacement {b a : Query} (ok : safe b a = true) :
    ∃ p, (p.target = "t" ∨ p.target = "u") ∧
      ∀ x ∈ b.blocks, ∃ y ∈ a.blocks, y.sources = x.sources.map (replaceSource p) := by
  obtain ⟨_,_,p,ht,rfl⟩ := (safe_exact b a).mp ok
  refine ⟨p,ht,?_⟩
  intro x hx
  refine ⟨applyBlock p x, ?_, source_effect p x⟩
  cases h : b.cte <;> simp [Query.blocks, h, applyPlan] at hx ⊢
  · rw [hx]
  · rcases hx with rfl | rfl <;> simp

theorem attr_preserved (p : Plan) (b : Block) (r : Ref) :
    (updateRef p b r).attr = r.attr := by
  unfold updateRef
  split <;> rfl

/-- Physical table changes cannot swap the two sides of an ON predicate
or change the column or threshold of a WHERE predicate. -/
theorem predicate_preserved (p : Plan) (b : Block) :
    (applyBlock p b).link.map (fun l => (l.left.attr,l.right.attr,l.outerJoin)) =
      b.link.map (fun l => (l.left.attr,l.right.attr,l.outerJoin)) ∧
    (applyBlock p b).test.map (fun t => (t.1.attr,t.2)) =
      b.test.map (fun t => (t.1.attr,t.2)) := by
  cases h : b.link <;> cases k : b.test <;> simp [applyBlock, h, k, attr_preserved]

/-- A resolved local qualifier tracks its original role. In particular a
different source explicitly aliased bad is not a use of table bad. -/
theorem follow_binder (p : Plan) (b : Block) (r : Ref) (s : Source)
    (mem : s ∈ b.sources) (bound : r.owner = s.name)
    (unique : ∀ other ∈ b.sources, other.name = s.name → other = s) :
    (updateRef p b r).owner = (replaceSource p s).name := by
  unfold updateRef
  split
  · rename_i h
    simp [List.any_eq_true] at h
    obtain ⟨⟨keep,owner⟩, t, ht, bad, bare⟩ := h
    have eq : t = s := unique t ht (by rw [← bound, owner]; simp [Source.name,bare,bad])
    subst t
    simp [replaceSource, Source.name, bad, bare, keep]
  · rename_i h
    by_cases bad : s.table = "bad"
    · by_cases bare : s.binder = ""
      · cases keep : p.preserveName with
        | true => simp [replaceSource, Source.name, bad, bare, keep, bound]
        | false =>
          have present : b.sources.any (fun t => t.table == "bad" && t.binder.isEmpty) = true :=
            List.any_eq_true.mpr ⟨s,mem,by simp [bad,bare]⟩
          exfalso
          apply h
          rw [present, bound]
          simp [Source.name,bad,bare,keep]
      · simp [replaceSource,Source.name,bad,bare,bound]
    · simp [replaceSource,bad,bound]

theorem all_repaired {b a : Query} (ok : safe b a = true) :
    ∀ y ∈ a.blocks, ∀ t ∈ y.sources, t.table ≠ "bad" := by
  obtain ⟨_,_,p,ht,rfl⟩ := (safe_exact b a).mp ok
  intro y hy
  have orig : ∃ x ∈ b.blocks, y = applyBlock p x := by
    cases h : b.cte <;> simp [Query.blocks, h, applyPlan] at hy ⊢
    · exact hy
    · exact hy
  obtain ⟨x,_,rfl⟩ := orig
  intro t hmem
  rw [source_effect] at hmem
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hmem
  by_cases bad : s.table = "bad"
  · rcases ht with a | a <;> simp [replaceSource,bad,a]
  · simp [replaceSource,bad]

/-! SQL pairs, generated by changing one authorization dimension at a time. -/
private def ra : Ref := ⟨"r","a"⟩
private def sa : Ref := ⟨"s","a"⟩
private def rb : Ref := ⟨"r","b"⟩
private def anyA : Ref := ⟨"","a"⟩
private def link (table : String) : Link :=
  {source := ⟨table,"s"⟩, left := ra, right := sa}
private def missing : Block :=
  {source := ⟨"bad","r"⟩, cols := [.col ra], test := some (ra,0)}
private def root (b : Block) : Query := ⟨b,none⟩
private def wrapped (b : Block) : Query :=
  ⟨{source := ⟨"q",""⟩, cols := [.col ⟨"q","a"⟩]}, some b⟩

structure Example where
  label : String
  before : Query
  after : Query

private def fromCases (table : String) : List Example :=
  let b := missing
  let a := {b with source := ⟨table,"r"⟩}
  let target := if table = "t" then "b" else "c"
  let other := if table = "t" then "u" else "t"
  let versions : List (String × Block) :=
    [("replace",a),
     ("literal",{a with cols := [.lit 7]}),
     ("column",{a with cols := [.col ⟨"r",target⟩]}),
     ("wider",{a with cols := [.col ra,.lit 7]}),
     ("join",{a with link := some (link other)}),
     ("left",{a with link := some {(link other) with outerJoin := true}}),
     ("filter",{a with test := some (ra,1)}),
     ("drop",{a with test := none}),
     ("predicate",{a with test := some (⟨"r",target⟩,0)})]
  let outer := wrapped a
  let changed := {outer.root with cols := [.lit 7]}
  (versions.flatMap fun (label,t) =>
    [⟨"from-" ++ table ++ "-" ++ label,root b,root t⟩,
     ⟨"cte-" ++ table ++ "-" ++ label,wrapped b,wrapped t⟩]) ++
    [⟨"outer-" ++ table, wrapped b, {outer with root := changed}⟩,
     ⟨"outer-join-" ++ table, wrapped b, {outer with root :=
        {outer.root with link := some { (link other) with left := ⟨"q","a"⟩ }}}⟩]

private def joinCases (isLeft : Bool) : List Example :=
  let mode := if isLeft then "left" else "inner"
  let b := {missing with
    source := ⟨"t","r"⟩, cols := [.col rb], link := some {link "bad" with outerJoin := isLeft}}
  let j := {link "u" with outerJoin := isLeft}
  let a := {b with link := some j}
  let versions : List (String × Block) :=
    [("replace",a),
     ("predicate",{a with link := some {j with right := ⟨"s","c"⟩}}),
     ("mode",{a with link := some {j with outerJoin := !isLeft}}),
     ("project",{a with cols := [.col sa]}),
     ("remove",{a with link := none}),
     ("filter",{a with test := some (ra,1)})]
  versions.flatMap fun (key,t) =>
    [⟨mode ++ "-" ++ key,root b,root t⟩,
     ⟨mode ++ "-cte-" ++ key,wrapped b,wrapped t⟩]

private def repeatedCases : List Example :=
  let b := {missing with link := some (link "bad")}
  let versions : List (String × String) :=
    [("t","t"), ("u","u"), ("t","u"), ("u","t"), ("t","bad"), ("bad","u")]
  versions.map fun (x,y) =>
    ⟨"repeat-" ++ x ++ "-" ++ y,root b,
      root {b with source := ⟨x,"r"⟩,link := some (link y)}⟩

private def implicitCases : List Example :=
  let old : Ref := ⟨"bad","a"⟩
  let newRef : Ref := ⟨"t","a"⟩
  let b : Block := {source := ⟨"bad",""⟩, cols := [.col old], test := some (old,0)}
  let plain : Block := {b with cols := [.col anyA],test := some (anyA,0)}
  let amb := {b with link := some {link "u" with source := ⟨"u","t"⟩,left := old,right := newRef}}
  let x : Plan := ⟨"t",false⟩
  let y : Plan := ⟨"t",true⟩
  let corrected := applyBlock x b
  [⟨"implicit-rename",root b,root corrected⟩,
   ⟨"implicit-alias",root b,root (applyBlock y b)⟩,
   ⟨"implicit-partial",root b,root {corrected with test := b.test}⟩,
   ⟨"implicit-ordinary",root plain,root (applyBlock x plain)⟩,
   ⟨"implicit-ordinary-alias",root plain,root (applyBlock y plain)⟩,
   ⟨"implicit-cte",wrapped b,wrapped corrected⟩,
   ⟨"implicit-cte-alias",wrapped b,wrapped (applyBlock y b)⟩,
   ⟨"capture",root amb,root (applyBlock x amb)⟩,
   ⟨"capture-avoided",root amb,root (applyBlock y amb)⟩]

private def mixedCases : List Example :=
  let b := {missing with link := some (link "u"), cols := [.col ra,.col ⟨"s","badcol"⟩]}
  let a := {b with source := ⟨"t","r"⟩}
  let z := {missing with
    source := ⟨"t","z"⟩,cols := [.col ⟨"z","a"⟩],test := some (⟨"z","a"⟩,0)}
  [⟨"other-error", root b, root a⟩,
   ⟨"other-error-changed", root b, root {a with cols := [.col ra,.col sa]}⟩,
   ⟨"other-error-missing", root b, root {a with cols := [.col ra]}⟩,
   ⟨"change-binder",root missing,root z⟩,
   ⟨"outer-swap", wrapped missing, root {missing with source := ⟨"t","r"⟩}⟩]

def corpus : List Example :=
  fromCases "t" ++ fromCases "u" ++ joinCases false ++ joinCases true ++
  repeatedCases ++ implicitCases ++ mixedCases

def dump : IO Unit := do
  for ex in corpus do
    IO.println (String.intercalate "\t"
      [ex.label, ex.before.sql, ex.after.sql, toString (legacy ex.before ex.after),
        toString (safe ex.before ex.after)])

theorem projection_counterexample :
    let b := root missing
    let a := root {missing with source := ⟨"t","r"⟩, cols := [.lit 7]}
    legacy b a = true ∧ safe b a = false := by decide

theorem join_counterexample :
    let b := root {missing with source := ⟨"t","r"⟩,link := some (link "bad")}
    let a := root {missing with source := ⟨"t","r"⟩,link := some (link "u")}
    legacy b a = false ∧ safe b a = true := by decide

#guard safe (root missing) (root {missing with source := ⟨"t","r"⟩})
#guard !safe (root missing) (root {missing with source := ⟨"t","r"⟩,test := none})
#guard !safe (root missing) (root {missing with source := ⟨"t","r"⟩,link := some (link "u")})
#guard !safe (root {missing with link := some (link "bad")})
  (root {missing with source := ⟨"t","r"⟩,link := some (link "u")})
#guard safe (root {missing with link := some (link "bad")})
  (root {missing with source := ⟨"u","r"⟩,link := some (link "u")})
#guard corpus.length == 84

end EngineeringTableFrame
