import Std
namespace AliasQuoting

/- The adapter must supply typed, nonoverlapping spans of the same SQL.
   Only an identifier in an allowed role can receive a quote. The lexer,
   keyword catalogue, and server interpretation are checked separately. -/
inductive Role where
  | tableAlias | outputAlias | qualifier | unqualified
  | afterDot | functionName | literal | other
  deriving DecidableEq

structure Piece where
  role : Role
  name : String
  quoted : Bool
  spanMatches : Bool
  deriving DecidableEq

def permitted : Role → Bool
  | .tableAlias | .outputAlias | .qualifier | .unqualified => true
  | _ => false

def write (reserved : String → Bool) (p : Piece) : Bool :=
  permitted p.role && !p.quoted && p.spanMatches && reserved p.name

def patch (reserved : String → Bool) (p : Piece) : Piece :=
  if write reserved p then {p with quoted := true} else p

def observe (p : Piece) := (p.role,p.name)

def render (p : Piece) : String :=
  if p.quoted then "`" ++ p.name ++ "`" else p.name

theorem exactScope (d : String → Bool) (p : Piece) :
    patch d p ≠ p ↔
    permitted p.role = true ∧ p.quoted = false ∧ p.spanMatches = true ∧ d p.name = true := by
  cases p with
  | mk r n q s =>
    cases q <;> cases s <;> simp [patch,write]

theorem preservesRead (d : String → Bool) (p : Piece) : observe (patch d p) = observe p := by
  unfold patch
  split <;> rfl

theorem preservesAll (d : String → Bool) (ps : List Piece) :
    (ps.map (patch d)).map observe = ps.map observe := by
  simp [List.map_map, Function.comp_def, preservesRead]

theorem noSecondEdit (d : String → Bool) (p : Piece) : patch d (patch d p) = patch d p := by
  by_cases h : write d p = true
  · rw [show patch d p = {p with quoted := true} from if_pos h]
    simp [patch,write]
  · rw [show patch d p = p from if_neg h]
    exact if_neg h

theorem wordIsNotAuthority (p : Piece) (hd : permitted p.role = false)
    (d : String → Bool) : render (patch d p) = render p := by
  simp [patch,write,hd]

theorem quotePair (d : String → Bool) (n : String) (hit : d n = true) :
    render (patch d ⟨.tableAlias,n,false,true⟩) =
    render (patch d ⟨.qualifier,n,false,true⟩) ∧
    render (patch d ⟨.qualifier,n,false,true⟩) = "`" ++ n ++ "`" := by
  simp [patch,write,permitted,hit,render]

theorem keepToken (d : String → Bool) (n : String) :
    render (patch d ⟨.functionName,n,false,true⟩) = n ∧
    render (patch d ⟨.afterDot,n,false,true⟩) = n ∧
    render (patch d ⟨.literal,n,false,true⟩) = n := by
  simp [patch,write,permitted,render]

theorem adjacent (d : String → Bool) (xs ys : List Piece) :
    (xs++ys).map (patch d) = xs.map (patch d) ++ ys.map (patch d) := List.map_append

theorem noRuleNoChange (d : String → Bool) (ps : List Piece)
    (absent : ∀ p ∈ ps, d p.name = false) : ps.map (patch d) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at absent
    rw [List.map_cons,ih absent.2]
    simp [patch,write,absent.1]

#print axioms exactScope
#print axioms preservesRead
#print axioms preservesAll
#print axioms noSecondEdit
#print axioms wordIsNotAuthority
#print axioms quotePair
#print axioms keepToken
#print axioms adjacent
#print axioms noRuleNoChange
end AliasQuoting
