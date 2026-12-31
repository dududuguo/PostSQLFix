import Std

/-!
Executable FK frame fragment. Diagnostics are supplied by the real MySQL
analyzer with t(a,b), u(a,c), v(a,d), keys u.a and v.a, and declared paths
t.a -> u.a -> v.a. Each tested block has at most one distinct missing
qualified source, x.c or x.d. Original ON predicates are valid.

The old fallback compared projections and WHERE in separate calls to
_binding_match, kept old JOINs as a subsequence, and recursively protected
any SELECT inside WHERE. The reference checks the exact ordered suffix
against the supplied path and checks the rebuilt query as a whole. A pure
local binding edit has different permissions and adds no JOIN.

The booleans are frame decisions (allow_restructure=True). They are not
guarantees about the final query result or monitor acceptance.
-/
set_option autoImplicit false
namespace EngineeringFK

structure Link where
  table : String
  binder : String
  lhs : String
  rhs : String
  mode : String := "JOIN"
  deriving DecidableEq, Repr

def Link.sql (l : Link) :=
  let name := if l.table == l.binder then "" else " AS " ++ l.binder
  s!" {l.mode} {l.table}{name} ON {l.lhs}={l.rhs}"

structure Block where
  cols : List String := ["x.c"]
  joins : List Link := []
  test : String := "x.a"
  bound : Nat := 1
  deriving DecidableEq, Repr

def Block.sql (b : Block) :=
  let proj := String.intercalate "," b.cols
  "SELECT " ++ proj ++ " FROM t x" ++ String.join (b.joins.map Link.sql) ++
    s!" WHERE {b.test}>{b.bound}"

inductive Query where
  | plain (b : Block)
  | cte (b : Block) (outer : String)
  | nested (outer inner : Block)
  deriving DecidableEq, Repr

def Query.sql : Query → String
  | .plain b => b.sql
  | .cte b out => "WITH q AS (" ++ b.sql ++ ") SELECT " ++ out ++ " FROM q"
  | .nested p q => p.sql ++ " AND EXISTS (" ++ q.sql ++ ")"

def writable (s : String) := s == "x.c" || s == "x.d"

/-- Compare aligned slots. Only a granted column can be rebound. -/
def binding (xs ys : List String) :=
  let pairs := xs.zip ys
  xs.length == ys.length && pairs.all fun (x,y) =>
    (x == y || (writable x && y != "42")) &&
    pairs.all (fun (s,t) => s != x || y == t)

def localBlock (o n : Block) :=
  decide (o.joins = n.joins) && o.bound == n.bound &&
  binding (o.test :: o.cols) (n.test :: n.cols)

def noSelf (b : Block) := b.joins.all fun l =>
  l.lhs != l.rhs || l.lhs == "1"

def oldBlock (o n : Block) : Bool :=
  noSelf n && o.bound == n.bound &&
    binding o.cols n.cols && binding [o.test] [n.test] &&
    decide (o.joins.Sublist n.joins)

def legacy : Query → Query → Bool
  | .plain b, .plain a => oldBlock b a
  | .cte b x, .cte a y => x == y && oldBlock b a
  | .nested b c, .nested a d => oldBlock b a && oldBlock c d && localBlock c d
  | _, _ => false

/-- One declared equality, in either orientation, using the previous role. -/
def hop (fromAlias table : String) (l : Link) : Bool :=
  (l.mode == "JOIN" || l.mode == "INNER JOIN") && l.table == table &&
  (((l.lhs,l.rhs) == (fromAlias ++ ".a", l.binder ++ ".a")) ||
   ((l.rhs,l.lhs) == (fromAlias ++ ".a", l.binder ++ ".a")))

def route : List Link → Option (String × String)
  | [a] => if hop "x" "u" a then some ("x.c",a.binder ++ ".c") else none
  | [a,b] => if hop "x" "u" a && hop a.binder "v" b then
      some ("x.d",b.binder ++ ".d") else none
  | _ => none

def rebuild (b : Block) (extra : List Link) (src dst : String) : Block :=
  let subst := fun r => if r = src then dst else r
  {b with cols := b.cols.map subst, test := subst b.test, joins := b.joins ++ extra}

def pathBlock (b a : Block) : Bool :=
  let extra := a.joins.drop b.joins.length
  match route extra with
  | none => false
  | some (src,dst) =>
      (b.test :: b.cols).contains src &&
      decide (("x" :: a.joins.map Link.binder).Nodup) &&
      decide (a = rebuild b extra src dst)

def single (b a : Block) := localBlock b a || pathBlock b a

def reference : Query → Query → Bool
  | .plain b, .plain a => single b a
  | .cte b x, .cte a y => x == y && single b a
  | .nested b c, .nested a d =>
    (localBlock b a && localBlock c d) ||
    (pathBlock b a && decide (c = d)) || (decide (b = a) && pathBlock c d)
  | _, _ => false

theorem path_exact (b a : Block) :
    pathBlock b a = true ↔
      ∃ suffix src dst, route suffix = some (src,dst) ∧ src ∈ b.test :: b.cols ∧
        ("x" :: a.joins.map Link.binder).Nodup ∧ a = rebuild b suffix src dst := by
  constructor
  · intro h
    simp only [pathBlock] at h
    split at h
    · contradiction
    · rename_i src dst e
      simp only [Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
      exact ⟨_,src,dst,e,h.1.1,h.1.2,h.2⟩
  · rintro ⟨ls,src,dst,routeEq,mem,fresh,eq⟩
    have tail : a.joins.drop b.joins.length = ls := by simp [eq,rebuild]
    simp only [pathBlock,tail,routeEq,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq]
    exact ⟨⟨mem,fresh⟩,eq⟩

theorem path_protects (b a : Block) (ok : pathBlock b a = true) :
    b.joins <+: a.joins ∧ a.bound = b.bound ∧ a.cols.length = b.cols.length ∧
    (writable b.test = false → a.test = b.test) := by
  obtain ⟨ls,src,dst,r,_,_,rfl⟩ := (path_exact b a).mp ok
  have hs : writable src = true := by
    unfold route at r
    split at r <;> try contradiction
    all_goals split at r <;> simp at r <;> simp [← r.1, writable]
  refine ⟨⟨ls,rfl⟩,rfl,by simp [rebuild],?_⟩
  intro h
  have ne : b.test ≠ src := fun e => by rw [e,hs] at h; contradiction
  simp [rebuild,ne]

structure Case where
  label : String
  before : Query
  after : Query

private def direct : Link := ⟨"u","y","x.a","y.a","JOIN"⟩
private def second : Link := ⟨"v","z","y.a","z.a","JOIN"⟩
private def peer : Link := ⟨"t","r","x.a","r.a","JOIN"⟩
private def missing : Block := {}
private def fixed : Block := {cols := ["y.c"], joins := [direct]}
private def stable : Block := {cols := ["x.b"]}

def singleCases : List Case :=
  let variants : List (String × Block) :=
    [("direct",fixed),
     ("inner",{fixed with joins := [{direct with mode := "INNER JOIN"}]}),
     ("left",{fixed with joins := [{direct with mode := "LEFT JOIN"}]}),
     ("reverse",{fixed with joins := [{direct with lhs := "y.a",rhs := "x.a"}]}),
     ("tautology",{fixed with joins := [{direct with lhs := "1",rhs := "1"}]}),
     ("self",{fixed with joins := [{direct with rhs := "x.a"}]}),
     ("bad-key",{fixed with joins := [{direct with lhs := "x.b"}]}),
     ("bad-key-right",{fixed with joins := [{direct with rhs := "y.c"}]}),
     ("wrong-column",{fixed with cols := ["y.a"]}),
     ("unrelated",{fixed with cols := ["x.b"]}),
     ("constant",{fixed with cols := ["42"]}),
     ("wider",{fixed with cols := ["y.c","x.b"]}),
     ("filter",{fixed with bound := 2}),
     ("other-filter",{fixed with test := "x.b"}),
     ("extra-hop",{fixed with joins := [direct,second]}),
     ("table-name",{fixed with cols := ["u.c"],joins := [{direct with binder := "u",rhs := "u.a"}]}),
     ("local",stable)]
  variants.flatMap fun (key,t) =>
    [⟨key,.plain missing,.plain t⟩,
     ⟨"cte-" ++ key,.cte missing "q.c",.cte t "q.c"⟩,
     ⟨"sub-" ++ key,.nested stable missing,.nested stable t⟩]

def repeatedCases : List Case :=
  let b : Block := {cols := ["x.c","x.b","x.c"],test := "x.c"}
  let a := rebuild b [direct] "x.c" "y.c"
  let localFix := rebuild b [] "x.c" "x.a"
  let variants : List (String × Block) :=
    [("all",a),("split",{a with test := "y.a"}),
     ("stale",{a with test := "x.c"}),
     ("conflict",{a with cols := ["y.c","x.b","y.a"]}),
     ("unaffected",{a with cols := ["y.c","x.a","y.c"]}),
     ("local",localFix),("local-split",{localFix with test := "x.b"})]
  variants.map fun (key,t) => ⟨"repeat-" ++ key,.plain b,.plain t⟩

def hops : List Case :=
  let b : Block := {cols := ["x.d","x.b"],test := "x.d"}
  let a := rebuild b [direct,second] "x.d" "z.d"
  let variants : List (String × Block) :=
    [("valid",a),
     ("reverse",{a with joins := [direct,{second with lhs := "z.a",rhs := "y.a"}]}),
     ("skip",{a with joins := [{second with lhs := "x.a"}]}),
     ("wrong-anchor",{a with joins := [direct,{second with lhs := "x.a"}]}),
     ("wrong-first",{a with joins := [{direct with lhs := "x.b"},second]}),
     ("wrong-second",{a with joins := [direct,{second with rhs := "z.d"}]}),
     ("left-second",{a with joins := [direct,{second with mode := "LEFT JOIN"}]}),
     ("mixed",{a with test := "x.a"}),
     ("local",rebuild b [] "x.d" "x.b")]
  variants.map fun (key,t) => ⟨"multihop-" ++ key,.plain b,.plain t⟩

def frames : List Case :=
  let b : Block := {missing with joins := [peer]}
  let a := {fixed with joins := [peer,direct]}
  [⟨"prior",.plain b,.plain a⟩,
   ⟨"wrong-role",.plain b,.plain {a with joins := [peer,{direct with lhs := "r.a"}]}⟩,
   ⟨"changed-on",.plain b,.plain {a with joins := [{peer with lhs := "x.b"},direct]}⟩,
   ⟨"dropped",.plain b,.plain fixed⟩,
   ⟨"protected-outer",.cte missing "q.c",.cte fixed "42"⟩,
   ⟨"both",.nested missing missing,.nested fixed fixed⟩,
   ⟨"outer-only",.nested missing missing,.nested fixed missing⟩,
   ⟨"inner-only",.nested missing missing,.nested missing fixed⟩,
   ⟨"other-inner",.nested missing missing,.nested fixed stable⟩,
   ⟨"outer-local",.nested missing missing,.nested stable missing⟩,
   ⟨"inner-local",.nested missing missing,.nested missing stable⟩]

def corpus := singleCases ++ repeatedCases ++ hops ++ frames

def dump : IO Unit :=
  for ex in corpus do
    let old := legacy ex.before ex.after
    let new := reference ex.before ex.after
    IO.println s!"{ex.label}\t{old.toNat}\t{new.toNat}\t{ex.before.sql}\t{ex.after.sql}"

theorem unlisted_join :
    let b := Query.plain missing
    let a := Query.plain {fixed with joins := [{direct with lhs := "1",rhs := "1"}]}
    legacy b a = true ∧ reference b a = false := by decide

theorem authorized_nested :
    let b := Query.nested stable missing
    let a := Query.nested stable fixed
    legacy b a = false ∧ reference b a = true := by decide

#guard reference (.plain missing) (.plain fixed)
#guard reference (.plain missing) (.plain stable)
#guard !reference (.plain missing) (.plain {fixed with cols := ["x.b"]})
#guard !reference (.nested missing missing) (.nested fixed fixed)
#guard corpus.length == 78

end EngineeringFK
