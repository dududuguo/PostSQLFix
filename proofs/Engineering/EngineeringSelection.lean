import Std

/-!
Selection in validation/layers/gamma.py and analysis/similarity.py.
The fixture domain uses ASCII identifiers, current sources p and q, and
the shortest node count from each source returned by find_paths. Zero
denotes no path. The SQL generator below fixes exactly which qualified
names contribute to coverage. Similarity is rational on this domain.

The old index in an exact score and strict improvement in the two
similarity loops both select the first minimum. The MySQL revision
uses the same scores and chooses a canonical name only among minima.
The proofs below allow arbitrary finite candidate lists. They do not
assume that an externally computed score or JOIN graph is correct.
-/
set_option autoImplicit false
namespace EngineeringSelection

structure Offer where
  priority : List Rat
  table : String
  column : String
  deriving Repr, DecidableEq

def Offer.names (c : Offer) : List String :=
  [c.table.toLower,c.table,c.column.toLower,c.column]

def front (xs : List Offer) : List Offer :=
  xs.filter fun a => xs.all fun b => decide (a.priority ≤ b.priority)

def pick (mysql : Bool) (xs : List Offer) : Option Offer :=
  if mysql then (front xs).minOn? Offer.names else xs.minOn? Offer.priority

def normalize (s : String) : String :=
  .ofList (s.toLower.toList.filter Char.isAlphanum)

def words : List (String × String) :=
  [("lowest","low"),("highest","high"),("lowgrade","lowgrade"),
   ("highgrade","highgrade"),("lowestgrade","lowgrade"),("highestgrade","highgrade")]

def tokens (s : String) : List String :=
  ((s.toList.splitBy fun x y => x.isDigit == y.isDigit).map String.ofList).eraseDups

def similarity (left right : String) : Rat := Id.run do
  let x := left.toLower
  let y := right.toLower
  if x == y then return 1
  let a := normalize x
  let b := normalize y
  if a == b then return 95 / 100
  if words.contains (a,b) || words.contains (b,a) then return 9 / 10
  if a.contains b || b.contains a then return 8 / 10
  let ts := tokens a
  let us := tokens b
  let common := (ts.filter fun t => us.contains t).length
  let total := (ts ++ us).eraseDups.length
  if 10 * common > 7 * total then return 85 / 100
  let n := max x.length y.length
  if n ≤ min x.length y.length + 2 then
    let count := ((x.toList.zip y.toList).filter fun p => p.1 == p.2).length
    if 10 * count > 6 * n then return (count : Rat) / (n : Rat)
  if x.trimAscii.toString == y.trimAscii.toString then return 9 / 10
  return 0

inductive Mode where
  | other | nearby | fault
  deriving Repr, DecidableEq

structure Source where
  name : String
  p : Nat
  q : Nat
  cols : List String
  deriving Repr, DecidableEq

structure Query where
  mode : Mode
  target : String
  preferred : String
  qualified : Bool
  deriving Repr, DecidableEq

def Query.sql (r : Query) : String :=
  if r.qualified then
    s!"SELECT p.{r.target}, p.tag, p.flag FROM p JOIN q ON p.id=q.id"
  else "-"

def Query.refs (r : Query) : List String :=
  if r.qualified then [r.target.toLower,"tag","flag","id"].eraseDups else []

def Source.has (s : Source) (c : String) : Bool :=
  s.cols.any fun x => x.toLower == c.toLower

def Query.eligible (r : Query) (s : Source) : Bool :=
  (s.name.toLower == "p" || s.name.toLower == "q") == (r.mode == .nearby)

/-- Distances in this finite, depth-four path interface are in 2..5.
Six represents infinity and follows every successful observation. -/
def distance (n : Nat) : Nat := if n == 0 then 6 else n

def exactOffer (r : Query) (s : Source) : Offer :=
  let coverage := (r.refs.filter s.has).length
  let preferred := if r.preferred == "p" then s.p else if r.preferred == "q" then s.q else 0
  let direct := if preferred == 2 then 0 else 1
  let closest := min (distance s.p) (distance s.q)
  let score : List Rat :=
    [-(coverage : Rat),direct,distance preferred,closest,s.name.length]
  ⟨if r.mode == .fault then [] else score,s.name,r.target⟩

/-- Both loops discard equality at the outer threshold 0.7. For local
sources the inner maximum then outer maximum has the same order as
flattening the columns in table order. -/
def similarOffer (r : Query) (table column : String) : Option Offer :=
  let score := similarity r.target column
  if score > 7 / 10 then some ⟨[-score],table,column⟩ else none

def exacts (r : Query) (ss : List Source) : List Offer :=
  if r.mode == .nearby then [] else
  ((ss.filter r.eligible).filter fun s => s.has r.target).map (exactOffer r)

def similars (r : Query) (ss : List Source) : List Offer :=
  (ss.filter r.eligible).flatMap fun s => s.cols.filterMap (similarOffer r s.name)

def options (r : Query) (ss : List Source) : List Offer :=
  let xs := exacts r ss
  if xs.isEmpty then similars r ss else xs

def lookup (mysql : Bool) (r : Query) (ss : List Source) : Option Offer :=
  pick mysql (options r ss)

def outcome (mysql : Bool) (r : Query) (ss : List Source) : String :=
  match lookup mysql r ss with
  | none => "-"
  | some best =>
    let kind := if r.mode == .nearby then "local"
                else if (exacts r ss).isEmpty then "fuzzy" else "exact"
    s!"{kind}:{best.table}:{best.column}"

def joinOffer (sql : String) : Offer := ⟨[sql.length],sql,""⟩

def firstJoin (mysql : Bool) (sqls : List String) : Option String :=
  (pick mysql (sqls.map joinOffer)).map Offer.table

/-! Differential wire format, no header. The Python side preserves order
when constructing its table and column iterables. The local branch uses
the p/q order shown here. The fault branch injects a path-finder failure. -/
def Source.wire (s : Source) : String :=
  s!"{s.name}:{s.p}:{s.q}:{String.intercalate "," s.cols}"

def Query.wire (r : Query) (ss : List Source) : String :=
  let mode := match r.mode with
    | .other => "other"
    | .nearby => "local"
    | .fault => "fault"
  String.intercalate "\t" [mode,r.target,r.preferred,r.sql,
    String.intercalate ";" (ss.map Source.wire),outcome false r ss,outcome true r ss]

def permutations3 (a b c : Source) : List (List Source) :=
  [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]]

def rankingCases : List (Query × List Source) :=
  let a : Source := ⟨"zeta",2,0,["acct","flag"]⟩
  let b : Source := ⟨"Beta",0,2,["ACCT","tag"]⟩
  let c : Source := ⟨"beta",3,4,["acct","flag","tag"]⟩
  let p : Source := ⟨"p",0,0,["tag","flag","id"]⟩
  let q : Source := ⟨"q",0,0,["id"]⟩
  let groups := [
    permutations3 a b c,
    permutations3 {a with p := 3,q := 2} {b with p := 4} {c with p := 0,q := 0},
    permutations3 {a with p := 0} {b with q := 0} {c with name := "K",p := 0,q := 0},
    permutations3 {a with p := 2,q := 2} {b with p := 2} {c with p := 2,q := 2,cols := ["acct","tag"]}]
  groups.flatten.flatMap fun ss =>
    [false,true].flatMap fun qualified =>
      ["p","q","-"].map fun preferred =>
        (⟨.other,"acct",preferred,qualified⟩,p :: q :: ss)

def exceptionCases : List (Query × List Source) :=
  (permutations3 ⟨"z",2,0,["acct"]⟩ ⟨"BETA",3,4,["acct"]⟩ ⟨"beta",0,0,["acct"]⟩).map fun ss =>
    (⟨.fault,"acct","p",true⟩,ss)

def pairs : List (String × List String) :=
  [("instance_group_id",["id","group_id"]),
   ("access_as_shared",["shared","access"]),
   ("dhcp_status",["status","dhcp"]),
   ("provider",["id","PRO"]),
   ("customerid",["customer_id","customer__ID","customer"]),
   ("lowestgrade",["lowgrade","grade"]),
   ("a2b3c4",["a2b3c5","a2b3c6"]),
   ("abcdefghij",["abcdefgxyz","mismatch"]),
   ("abcdefghij",["abcdefgxyz","abcdefghxy","abcdefghiZ"]),
   ("zzzz",["abcd","id"])]

def similarityCases : List (Query × List Source) :=
  pairs.flatMap fun (target,cols) =>
    [cols,cols.reverse].flatMap fun a =>
      [cols,cols.reverse].flatMap fun b =>
        let ns : Source := ⟨"Delta",0,0,a⟩
        let fs : Source := ⟨"alpha",2,0,b⟩
        let p : Source := ⟨"p",0,0,a⟩
        let q : Source := ⟨"q",0,0,b⟩
        let ignored : Source := ⟨"q",0,0,[target]⟩
        let other : Query := ⟨.other,target,"-",false⟩
        let nearby : Query := ⟨.nearby,target,"-",false⟩
        [(other,[ignored,ns,fs]),(other,[fs,ns,ignored]),
         (nearby,[p,q]),(nearby,[q,p])]

def priorityCases : List (Query × List Source) :=
  let p : Source := ⟨"p",0,0,["tag","flag","id"]⟩
  let q : Source := ⟨"q",0,0,["id"]⟩
  let a : Source := ⟨"a",2,0,["acct_no","acct_extra","flag","tag"]⟩
  let b : Source := ⟨"beta",0,0,["ACCT"]⟩
  let r : Query := ⟨.other,"acct","p",true⟩
  [(r,[a,b,p,q]),(r,[b,a,p,q]),(r,[a,p,q]),(r,[p,q]),
   (r,[{a with cols := ["tag","ACCT","acct"]},b,p,q])]

def corpus := rankingCases ++ exceptionCases ++ similarityCases ++ priorityCases

def dump : IO Unit :=
  for (r,ss) in corpus do
    IO.println (r.wire ss)

theorem inFront {xs : List Offer} {a : Offer} :
    a ∈ front xs ↔ a ∈ xs ∧ ∀ b ∈ xs, a.priority ≤ b.priority := by
  simp [front,List.all_eq_true]

theorem oldBest {xs : List Offer} {x : Offer} (h : pick false xs = some x) :
    x ∈ front xs := by
  have hm : x ∈ xs := List.minOn?_mem (f := Offer.priority) h
  have hn : xs ≠ [] := List.ne_nil_of_mem hm
  rw [show pick false xs = xs.minOn? Offer.priority from rfl,
      List.minOn?_eq_some_minOn hn] at h
  cases h
  exact inFront.mpr ⟨hm,fun _ hi => List.apply_minOn_le_of_mem hi⟩

theorem newBest {xs : List Offer} {x : Offer} (h : pick true xs = some x) :
    x ∈ front xs ∧ ∀ b ∈ front xs, x.names ≤ b.names := by
  have hm : x ∈ front xs := List.minOn?_mem (f := Offer.names) h
  have hn := List.ne_nil_of_mem hm
  rw [show pick true xs = (front xs).minOn? Offer.names from rfl,
      List.minOn?_eq_some_minOn hn] at h
  cases h
  exact ⟨hm,fun _ hi => List.apply_minOn_le_of_mem hi⟩

theorem tiePriority {xs : List Offer} {a b : Offer}
    (ha : a ∈ front xs) (hb : b ∈ front xs) : a.priority = b.priority := by
  obtain ⟨ma,pa⟩ := inFront.mp ha
  obtain ⟨mb,pb⟩ := inFront.mp hb
  exact Std.le_antisymm (pa _ mb) (pb _ ma)

/-- Correcting tie order preserves the winning numerical score. No
match stays no match, including lists filtered at the strict threshold. -/
theorem scoresPreserved (xs : List Offer) :
    (pick true xs).map Offer.priority = (pick false xs).map Offer.priority := by
  by_cases hn : xs = []
  · subst xs
    rfl
  have ho : pick false xs = some (xs.minOn Offer.priority hn) :=
    List.minOn?_eq_some_minOn hn
  have hx := oldBest ho
  have hf := List.ne_nil_of_mem hx
  have hc : pick true xs = some ((front xs).minOn Offer.names hf) :=
    List.minOn?_eq_some_minOn hf
  rw [ho,hc]
  exact congrArg some (tiePriority (newBest hc).1 hx)

theorem frontPerm {xs ys : List Offer} (p : xs.Perm ys) : (front xs).Perm (front ys) := by
  have eq : (fun a : Offer => xs.all fun b => decide (a.priority ≤ b.priority)) =
            (fun a : Offer => ys.all fun b => decide (a.priority ≤ b.priority)) :=
    funext fun _ => p.all_eq
  unfold front
  rw [eq]
  exact p.filter _

theorem stableWinner {xs ys : List Offer} (p : xs.Perm ys) :
    pick true xs = pick true ys := by
  have fp := frontPerm p
  by_cases hx : front xs = []
  · have hy := (hx ▸ fp : [].Perm (front ys)).nil_eq.symm
    simp only [pick,hx,hy,if_true]
  have hy : front ys ≠ [] := fun h => hx ((h ▸ fp : (front xs).Perm []).eq_nil)
  have h₁ : pick true xs = some ((front xs).minOn Offer.names hx) :=
    List.minOn?_eq_some_minOn hx
  have h₂ : pick true ys = some ((front ys).minOn Offer.names hy) :=
    List.minOn?_eq_some_minOn hy
  obtain ⟨a,ha⟩ := newBest h₁
  obtain ⟨b,hb⟩ := newBest h₂
  have e₁ := tiePriority a (fp.mem_iff.mpr b)
  have e₂ := Std.le_antisymm (ha _ (fp.mem_iff.mpr b)) (hb _ (fp.mem_iff.mp a))
  rw [h₁,h₂]
  suffices ∀ x y : Offer, x.priority = y.priority → x.names = y.names → x = y from
    congrArg some (this _ _ e₁ e₂)
  rintro ⟨s,t,c⟩ ⟨u,v,w⟩
  simp [Offer.names]
  grind

/-- A pair tied on every old component is settled by position alone.
This applies to exact ranks, fuzziness thresholds and JOIN length. -/
theorem firstOnTie (a b : Offer) (h : a.priority = b.priority) :
    pick false [a,b] = some a ∧ pick false [b,a] = some b := by
  have older (x y : Offer) (e : x.priority = y.priority) :
      pick false [x,y] = some x := by
    have ne : [x,y] ≠ [] := by simp
    change List.minOn? Offer.priority [x,y] = _
    rw [List.minOn?_eq_some_minOn ne,List.minOn_eq_head]
    · rfl
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | h'
      · exact Std.le_refl _
      · have eq := List.mem_singleton.mp h'
        simp only [List.head_cons,eq,e]
        exact Std.le_refl _
  exact ⟨older _ _ h,older _ _ h.symm⟩

theorem joinPermutation {xs ys : List String} (p : xs.Perm ys) :
    firstJoin true xs = firstJoin true ys := by
  unfold firstJoin
  rw [stableWinner (p.map joinOffer)]

theorem optionsPerm {r : Query} {xs ys : List Source}
    (exact : (exacts r xs).Perm (exacts r ys))
    (fuzzy : (similars r xs).Perm (similars r ys)) :
    (options r xs).Perm (options r ys) := by
  simp only [options,exact.isEmpty_eq]
  split
  · exact fuzzy
  · exact exact

theorem tablesPerm (r : Query) {xs ys : List Source} (p : xs.Perm ys) :
    lookup true r xs = lookup true r ys := by
  apply stableWinner
  apply optionsPerm
  · unfold exacts
    split
    · exact .refl _
    · exact ((p.filter _).filter _).map _
  · exact (p.filter _).flatMap_right _

theorem sameNames (s : Source) {cols : List String} (p : s.cols.Perm cols) :
    s.has = {s with cols := cols}.has := funext fun _ => p.any_eq

theorem sameExact (r : Query) (s : Source) {cols : List String} (p : s.cols.Perm cols) :
    exactOffer r s = exactOffer r {s with cols := cols} := by
  unfold exactOffer
  rw [sameNames s p]

/-- A column permutation inside any one table also leaves the result
unchanged. Repeated applications cover any finite sequence of shuffles. -/
theorem columnsPerm (r : Query) (before after : List Source) (s : Source)
    {cols : List String} (p : s.cols.Perm cols) :
    lookup true r (before ++ s :: after) =
    lookup true r (before ++ {s with cols := cols} :: after) := by
  apply stableWinner
  apply optionsPerm
  · have e : r.eligible s = r.eligible {s with cols := cols} := rfl
    unfold exacts
    split
    · exact .refl _
    · simp only [List.filter_append,List.filter_cons,e]
      split
      · simp only [List.filter_cons,sameNames s p]
        split <;> simp only [List.map_append,List.map_cons,sameExact r s p] <;> exact .refl _
      · exact .refl _
  · have e : r.eligible s = r.eligible {s with cols := cols} := rfl
    simp only [similars,List.filter_append,List.filter_cons,e]
    split
    · simp only [List.flatMap_append,List.flatMap_cons]
      exact List.Perm.append (.refl _) (List.Perm.append (p.filterMap _) (.refl _))
    · exact .refl _

theorem lookupScore (r : Query) (ss : List Source) :
    (lookup true r ss).map Offer.priority = (lookup false r ss).map Offer.priority :=
  scoresPreserved _

/-- Once a cross-table exact match is present, no similarity score can
override it. This property does not depend on how ties are ordered. -/
theorem preferExact (r : Query) (ss : List Source) (h : exacts r ss ≠ []) (mysql : Bool) :
    lookup mysql r ss = pick mysql (exacts r ss) := by
  simp [lookup,options,h]

/-- _find_all_join_paths sorts the unique SQL strings. Showing the full
order matters when the caller truncates the list to two alternatives. -/
def joinBefore (a b : String) : Bool :=
  if a.length == b.length then decide ([a.toLower,a] ≤ [b.toLower,b])
  else decide (a.length < b.length)

def sortedJoins (xs : List String) := xs.mergeSort joinBefore

theorem joinBeforeSpec (a b : String) :
    joinBefore a b = true ↔
    a.length < b.length ∨ (a.length = b.length ∧ [a.toLower,a] ≤ [b.toLower,b]) := by
  by_cases h : a.length = b.length <;> simp [joinBefore,h]

theorem joinTrans (a b c : String)
    (p : joinBefore a b = true) (q : joinBefore b c = true) :
    joinBefore a c = true := by
  rw [joinBeforeSpec] at p q ⊢
  rcases p with x|⟨x,h⟩ <;> rcases q with y|⟨y,k⟩
  · exact Or.inl (Nat.lt_trans x y)
  · exact Or.inl (Nat.lt_of_lt_of_eq x y)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨x.trans y,Std.le_trans h k⟩

theorem joinTotal (a b : String) : (joinBefore a b || joinBefore b a) = true := by
  rw [Bool.or_eq_true,joinBeforeSpec,joinBeforeSpec]
  rcases Nat.lt_trichotomy a.length b.length with h|h|h
  · exact .inl (.inl h)
  · rcases Std.le_total (a := [a.toLower,a]) (b := [b.toLower,b]) with h'|h'
    · exact .inl (.inr ⟨h,h'⟩)
    · exact .inr (.inr ⟨h.symm,h'⟩)
  · exact .inr (.inl h)

theorem joinSortedStable {xs ys : List String} (p : xs.Perm ys) :
    sortedJoins xs = sortedJoins ys := by
  apply List.Perm.eq_of_pairwise _ (List.pairwise_mergeSort joinTrans joinTotal xs)
    (List.pairwise_mergeSort joinTrans joinTotal ys)
    ((List.mergeSort_perm xs _).trans (p.trans (List.mergeSort_perm ys _).symm))
  intro a b _ _ x y
  rw [joinBeforeSpec] at x y
  rcases x with x|⟨x,h⟩ <;> rcases y with y|⟨y,k⟩
  · omega
  · omega
  · omega
  · have he := Std.le_antisymm h k
    exact (List.cons.inj (List.cons.inj he).2).1

def ambiguous : Query := ⟨.other,"provider","-",false⟩
def unreachable : Source := ⟨"Delta",0,0,["id"]⟩
def reachable : Source := ⟨"alpha",2,0,["id"]⟩

/-- For the substring rule both sources score 0.8. Having a usable path
does not enter the fuzzy priority. Choosing whichever name happens to be
first can therefore change the subsequent availability of a JOIN. -/
theorem orderDependence (s : List Rat) :
    let a : Offer := ⟨s,"Delta","id"⟩
    let b : Offer := ⟨s,"alpha","id"⟩
    [a,b].Perm [b,a] ∧ pick false [a,b] ≠ pick false [b,a] ∧
    pick true [a,b] = pick true [b,a] := by
  intro a b
  have p : [a,b].Perm [b,a] := List.Perm.swap _ _ _
  obtain ⟨h₁,h₂⟩ := firstOnTie a b rfl
  refine ⟨p,?_,stableWinner p⟩
  rw [h₁,h₂]
  intro h
  have e : "Delta" = "alpha" := congrArg Offer.table (Option.some.inj h)
  contradiction

#guard outcome false ambiguous [unreachable,reachable] == "fuzzy:Delta:id"
#guard outcome false ambiguous [reachable,unreachable] == "fuzzy:alpha:id"
#guard outcome true ambiguous [unreachable,reachable] == "fuzzy:alpha:id"
#guard outcome true ambiguous [reachable,unreachable] == "fuzzy:alpha:id"

#guard
    let r : Query := ⟨.other,"acct","p",true⟩
    let a : Source := ⟨"beta",2,0,["acct"]⟩
    let b : Source := ⟨"Beta",2,0,["acct"]⟩
    outcome false r [a,b] == "exact:beta:acct" &&
    outcome false r [b,a] == "exact:Beta:acct" &&
    outcome true r [a,b] == "exact:Beta:acct" &&
    outcome true r [b,a] == "exact:Beta:acct"

#guard
    let r : Query := ⟨.nearby,"dhcp_status","-",false⟩
    let a : Source := ⟨"q",0,0,["status","dhcp"]⟩
    let b : Source := ⟨"p",0,0,["status","dhcp"]⟩
    outcome false r [a,b] == "local:q:status" &&
    outcome true r [a,b] == "local:p:dhcp"

def sqlA := "JOIN A ON A.id=p.id"
def sqlB := "JOIN B ON B.id=p.id"

#guard firstJoin false [sqlB,sqlA] == some sqlB
#guard firstJoin true [sqlB,sqlA] == some sqlA
#guard sortedJoins [sqlB,sqlA] == [sqlA,sqlB]

#guard corpus.length == 315
#guard similarity "instance_group_id" "id" == 8/10
#guard similarity "provider" "id" == 8/10
#guard similarity "access_as_shared" "shared" == 8/10
#guard similarity "dhcp_status" "status" == 8/10
#guard similarity "abcdefghij" "abcdefgxyz" == 7/10
#guard similarOffer ⟨.nearby,"abcdefghij","-",false⟩ "p" "abcdefgxyz" == none
#guard similarity "highestgrade" "highgrade" == 9/10
#guard similarity "customerid" "customer_id" == 95/100
#guard similarity "a2b3c4" "a2b3c5" == 85/100
#guard similarity "abcdef" "abcdeg" == 5/6
#guard outcome true ⟨.fault,"acct","p",false⟩ [⟨"z",2,0,["acct"]⟩,⟨"Aa",0,0,["acct"]⟩] == "exact:Aa:acct"
#guard outcome true ⟨.other,"acct","p",true⟩ [⟨"a",2,0,["acct"]⟩,⟨"Z",0,0,["acct","flag"]⟩] == "exact:Z:acct"
#guard outcome true ⟨.other,"acct","p",false⟩ [⟨"a",0,2,["acct"]⟩,⟨"Z",2,0,["acct"]⟩] == "exact:Z:acct"
#guard outcome true ⟨.other,"acct","p",false⟩ [⟨"a",4,2,["acct"]⟩,⟨"Z",3,0,["acct"]⟩] == "exact:Z:acct"
#guard outcome true ⟨.other,"acct","-",false⟩ [⟨"a",4,0,["acct"]⟩,⟨"Z",3,0,["acct"]⟩] == "exact:Z:acct"
#guard outcome true ⟨.other,"acct","-",false⟩ [⟨"aaa",3,0,["acct"]⟩,⟨"Z",3,0,["acct"]⟩] == "exact:Z:acct"

end EngineeringSelection
