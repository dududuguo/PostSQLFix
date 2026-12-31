import Std

/-!
Constrained retry after an inconsistent column repair. The adapter identifies
aligned AST sites in the original query and a rejected draft. This fragment
starts after verifying that every grant is an explicitly qualified
COLUMN_NOT_FOUND, with no lookup plan. It contains ordinary identifiers
from t(a,b) and u(a,c), with no namespace or case conversions.

An approved plan rewrites only the selected block and source reference.
Text, literals, and the opposite side of each protected equality come from
the original query. Execution and progress are still checked by the monitor.
-/
set_option autoImplicit false
namespace EngineeringRebindRetry

abbrev Ref := String × String
abbrev Key := Nat × Ref     -- use block and original reference
abbrev Plan := Key × Ref
abbrev Catalog := List (List Ref) -- physical columns at each block

structure Site where
  key : Key
  draft : Ref
  deriving DecidableEq

inductive Piece where
  | text (original draft : String)
  | col (s : Site)
  | eq (l r : Site)
  deriving DecidableEq

def Piece.sites : Piece → List Site
  | .text _ _ => []
  | .col s => [s]
  | .eq l r => [l,r]

def valid (db : Catalog) (k : Key) (dest : Ref) : Bool :=
  let cols := db[k.1]?.getD []
  !k.2.1.isEmpty && cols.any (fun c => c.1 == k.2.1) &&
    !cols.contains k.2 && cols.contains dest

def targets (db : Catalog) (xs : List Site) (k : Key) : List Ref :=
  ((xs.filter fun s => s.key == k && valid db k s.draft).map Site.draft).eraseDups

/-- Model the source-to-target consistency test in _binding_match. -/
def consistent (xs : List Site) : Bool :=
  xs.all fun s => xs.all fun t => decide (s.key = t.key → s.draft = t.draft)

/-- The resulting reference at a site is independent of the draft. -/
def replaceAt (p : Plan) (s : Site) : Ref :=
  if s.key = p.1 then p.2 else s.key.2

def materialize (p : Plan) (xs : List Site) : List Site :=
  xs.map fun s => {s with draft := replaceAt p s}

def safeAt (p : Plan) : Piece → Bool
  | .eq l r => decide (replaceAt p l ≠ replaceAt p r)
  | _ => true

/-- Fixtures start with no self-equality. Check each reconstructed plan
against the original equalities after testing for at least two plausible
targets. Filtering can leave one admissible option. -/
def plans (db : Catalog) (q : List Piece) : List Plan :=
  let xs := q.flatMap Piece.sites
  let keys := (xs.map Site.key).eraseDups
  let candidates := keys.flatMap fun k =>
    let options := targets db xs k
    if 2 ≤ options.length then options.map (fun r => (k,r)) else []
  candidates.filter fun p => q.all (safeAt p)

def refText (x : Ref) := x.1 ++ "." ++ x.2
def quoted (x : Ref) := "`" ++ x.1 ++ "`.`" ++ x.2 ++ "`"

def render (text : String → String → String) (col : Site → String) (q : List Piece) :=
  String.join (q.map fun
    | .text s t => text s t
    | .col s => col s
    | .eq l r => col l ++ "=" ++ col r)

def original := render (fun s _ => s) (fun s => refText s.key.2)
def draft := render (fun _ t => t) (fun s => refText s.draft)
def renderPlan (p : Plan) := render (fun s _ => s) (fun s =>
  if s.key = p.1 then quoted p.2 else refText s.key.2)

theorem uniform (p : Plan) (xs : List Site) :
    consistent (materialize p xs) = true := by
  simp only [consistent, materialize, List.all_eq_true, List.mem_map, decide_eq_true_eq]
  rintro _ ⟨s,_,rfl⟩ _ ⟨t,_,rfl⟩ same
  change s.key = t.key at same
  change replaceAt p s = replaceAt p t
  simp [replaceAt,same]

theorem locality (p : Plan) (s : Site) (other : s.key.1 ≠ p.1.1 ∨ s.key.2 ≠ p.1.2) :
    replaceAt p s = s.key.2 := by
  have ne : s.key ≠ p.1 := by
    intro h
    simp [h] at other
  simp [replaceAt, ne]

theorem targets_exact (db : Catalog) (xs : List Site) (k : Key) (d : Ref) :
    d ∈ targets db xs k ↔ valid db k d = true ∧ ∃ s ∈ xs, s.key = k ∧ s.draft = d := by
  simp only [targets,List.mem_eraseDups,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨s,⟨hs,hk,hv⟩,rfl⟩
    exact ⟨hv,s,hs,hk,rfl⟩
  · rintro ⟨hv,s,hs,hk,rfl⟩
    exact ⟨s,⟨hs,hk,hv⟩,rfl⟩

theorem plan_sound (db : Catalog) (q : List Piece) (p : Plan) (h : p ∈ plans db q) :
    valid db p.1 p.2 = true ∧
    2 ≤ (targets db (q.flatMap Piece.sites) p.1).length ∧
    (∃ s ∈ q.flatMap Piece.sites, s.key = p.1 ∧ s.draft = p.2) ∧
    ∀ l r, Piece.eq l r ∈ q → replaceAt p l ≠ replaceAt p r := by
  simp only [plans,List.mem_filter,List.mem_flatMap,List.all_eq_true] at h
  obtain ⟨⟨k,_,hp⟩,safe⟩ := h
  split at hp
  · rename_i many
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    obtain ⟨validDest, witness⟩ := (targets_exact _ _ _ _).mp hd
    refine ⟨validDest,many,witness,?_⟩
    intro l r hmem
    exact of_decide_eq_true (safe _ hmem)
  · simp at hp

private theorem uniqueTargets : ∀ xs : List Ref, xs.eraseDups.Nodup
  | [] => by simp
  | x :: xs => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨?_,uniqueTargets _⟩
    rw [List.mem_eraseDups]
    simp
  termination_by xs => xs.length
  decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- At least two occurrences had genuinely different, catalog-valid
targets. This extension cannot trigger on a consistent draft just because
a source occurs many times. -/
theorem plan_requires_split (db : Catalog) (q : List Piece) (p : Plan)
    (h : p ∈ plans db q) : consistent (q.flatMap Piece.sites) = false := by
  obtain ⟨_,many,_,_⟩ := plan_sound db q p h
  let xs := q.flatMap Piece.sites
  have diff : ∃ a ∈ targets db xs p.1, ∃ b ∈ targets db xs p.1, a ≠ b := by
    have nd : (targets db xs p.1).Nodup := uniqueTargets _
    change 2 ≤ (targets db xs p.1).length at many
    revert nd many
    generalize targets db xs p.1 = ys
    intro nd many
    rcases ys with _ | ⟨a,_ | ⟨b,rest⟩⟩
    · simp at many
    · simp at many
    · exact ⟨a,by simp,b,by simp,fun e => (List.nodup_cons.mp nd).1 (by simp [e])⟩
  obtain ⟨a,ha,b,hb,ne⟩ := diff
  obtain ⟨_,s,hs,ks,asrc⟩ := (targets_exact _ _ _ _).mp ha
  obtain ⟨_,t,ht,kt,bsrc⟩ := (targets_exact _ _ _ _).mp hb
  apply Bool.eq_false_iff.mpr
  intro ok
  simp only [consistent,List.all_eq_true,decide_eq_true_eq] at ok
  exact ne (asrc.symm.trans ((ok s hs t ht (ks.trans kt.symm)).trans bsrc))


private def xa : Ref := ("x","a")
private def xb : Ref := ("x","b")
private def xc : Ref := ("x","c")
private def xz : Ref := ("x","zz")
private def xw : Ref := ("x","ww")
private def ya : Ref := ("y","a")
private def yc : Ref := ("y","c")
private def t := [xa,xb]
private def u := [xa,xc]

private def txt (s : String) := Piece.text s s
private def site (i : Nat) (dest : Ref) := Piece.col ⟨(i,xz),dest⟩
private def base (i : Nat) (a b : Ref) (table : String) :=
  [txt "SELECT ",site i a,txt (" AS v FROM " ++ table ++ " x WHERE "),site i b,txt ">0"]

structure Fixture where
  label : String
  db : Catalog
  sql : List Piece

private def simple : List Fixture :=
  [xa,xb,xc,xz,ya].flatMap fun p => [xa,xb,xc,xz,ya].map fun r =>
    ⟨"simple-" ++ refText p ++ "-" ++ refText r,[t],base 0 p r "t"⟩

private def three (a b c : Ref) : List Piece :=
  [txt "SELECT ",site 0 a,txt " AS v,",site 0 b,txt " AS w FROM t x WHERE ",site 0 c,txt ">0"]

private def triple : List Fixture :=
  [(xa,xa,xb),(xb,xa,xb),(xa,xa,xa),(xa,xc,xb),(xa,xz,xb),(xa,xc,xz)].map fun (a,b,c) =>
    ⟨"triple-" ++ refText a ++ "-" ++ refText b ++ "-" ++ refText c,[t],three a b c⟩

private def joined (a b : Ref) (reverse : Bool) : List Piece :=
  let bad : Site := ⟨(0,xz),b⟩
  let peer : Site := ⟨(0,ya),ya⟩
  [txt "SELECT ",site 0 a,txt " AS v FROM t x JOIN u y ON ",
   if reverse then .eq peer bad else .eq bad peer,txt " WHERE x.a>0"]

private def joins : List Fixture :=
  [false,true].flatMap fun side =>
    [(xa,ya),(ya,xb),(xa,xb),(ya,ya),(yc,ya)].map fun (a,b) =>
      ⟨"join-" ++ toString side ++ "-" ++ refText a ++ "-" ++ refText b,
       [t ++ [ya,yc]],joined a b side⟩

private def nesting : List Fixture :=
  [(xa,xb,xa,xc),(xa,xa,xa,xc),(xa,xb,xa,xa),(xb,xb,xc,xc),
   (xa,xc,xa,xb),(xa,xb,xc,xa)].flatMap fun (a,b,c,d) =>
    let name := refText a ++ "-" ++ refText b ++ "-" ++ refText c ++ "-" ++ refText d
    [⟨"nested-" ++ name,[u,t],
      base 1 a b "t" ++ [txt " AND EXISTS ("] ++ base 0 c d "u" ++ [txt ")"]⟩,
     ⟨"cte-" ++ name,[t,u],
      [txt "WITH p AS ("] ++ base 0 a b "t" ++
      [txt ") SELECT ",site 1 c,txt " AS out_v FROM u x JOIN p ON p.v=x.a WHERE ",site 1 d,txt ">0"]⟩]

private def literal : List Piece :=
  [txt "SELECT ",site 0 xa,txt " AS v, 'x.zz' AS token FROM t x /* x.zz */ WHERE ",
   site 0 xb,.text ">0" ">999"]

private def examples : List Fixture :=
  [⟨"protected-literal",[t],literal⟩,
   ⟨"not-repeated",[t],[txt "SELECT ",site 0 xa,txt " AS v FROM t x"]⟩,
   ⟨"cross-block-only",[u,t],
      [txt "SELECT ",site 1 xb,txt " FROM t x WHERE EXISTS (SELECT ",site 0 xc,txt " FROM u x)"]⟩,
   ⟨"independent",[t],[txt "SELECT ",site 0 xa,txt " AS v,",.col ⟨(0,xw),xb⟩,
     txt " AS w FROM t x WHERE ",site 0 xb,txt ">",.col ⟨(0,xw),xa⟩]⟩,
   ⟨"protected-neighbour",[t],[txt "SELECT ",site 0 xb,txt " AS v,",.col ⟨(0,xa),xb⟩,
     txt " AS w FROM t x WHERE ",site 0 xa,txt ">0"]⟩]

def corpus := simple ++ triple ++ joins ++ nesting ++ examples

def dump : IO Unit :=
  for ex in corpus do
    let candidates := (plans ex.db ex.sql).map fun p => renderPlan p ex.sql
    IO.println (String.intercalate "\t" ([ex.label, original ex.sql, draft ex.sql] ++ candidates))

theorem split_draft :
    let q := base 0 xa xb "t"
    consistent (q.flatMap Piece.sites) = false ∧
    plans [t] q = [((0,xz),xa),((0,xz),xb)] := by decide

theorem protected_text :
    renderPlan ((0,xz),xa) literal =
      "SELECT `x`.`a` AS v, 'x.zz' AS token FROM t x /* x.zz */ WHERE `x`.`a`>0" := by decide

#guard plans [t] (three xa xa xb) == [((0,xz),xa),((0,xz),xb)]
#guard plans [t] (three xa xa xa) == []
#guard plans [t] (three xa xc xb) == [((0,xz),xa),((0,xz),xb)]
#guard plans [t ++ [ya,yc]] (joined xa ya false) == [((0,xz),xa)]
#guard plans [t ++ [ya,yc]] (joined ya xb true) == [((0,xz),xb)]
#guard corpus.length == 58

end EngineeringRebindRetry
