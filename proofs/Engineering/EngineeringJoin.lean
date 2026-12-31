import Std

/-! Executable checks of the Python lookup planner. Inputs are decoded
identifier components from one SQL block. Case folding here is restricted
to ASCII. Table aliases have already been normalized for the session. -/
set_option autoImplicit false
namespace EngineeringJoin

def flatten (aliasName column : String) : String :=
  if aliasName.isEmpty then column else aliasName ++ "." ++ column

def legacy (aliasName column target : String) : Bool :=
  let ref := flatten aliasName column
  let tail := (ref.toList.reverse.takeWhile (· != '.')).reverse
  tail.map Char.toLower == target.toList.map Char.toLower

def safe (aliasName column target : String) : Bool :=
  let ref := (aliasName, column)
  ref.2.toList.map Char.toLower == target.toList.map Char.toLower

/-- The AST must distinguish both occurrences even if their displays collide. -/
theorem lostBoundary :
    flatten "f" "a.b" = flatten "f.a" "b" ∧
    legacy "f" "a.b" "b" = true ∧ safe "f" "a.b" "b" = false ∧
    legacy "f" "a.b" "A.B" = false ∧ safe "f" "a.b" "A.B" = true := by
  decide

/-- No checker using only the dotted display and proposed column can
implement structural comparison on all valid identifier components. -/
theorem noFlatChecker :
    ¬ ∃ f : String → String → Bool, ∀ a c t, f (flatten a c) t = safe a c t := by
  rintro ⟨f, h⟩
  have eq := h "f" "a.b" "b"
  rw [lostBoundary.1, h "f.a" "b" "b"] at eq
  exact (by decide : safe "f.a" "b" "b" ≠ safe "f" "a.b" "b") eq

/-- roles lists all local aliases of the edge source table. With no qualifier
each occurrence is an option for the proposer. A qualified reference can
use a different alias only for a unique local occurrence of that source. -/
def roleOK (qualifier aliasName : String) (roles : List String) : Bool :=
  roles.contains aliasName &&
    (qualifier.isEmpty || aliasName == qualifier || roles.length == 1)

theorem repeatedRole (q a : String) (roles : List String)
    (hq : q.isEmpty = false) (many : 1 < roles.length) :
    roleOK q a roles = true ↔ a ∈ roles ∧ a = q := by
  have ne : roles.length ≠ 1 := Nat.ne_of_gt many
  simp [roleOK, hq, ne]

/-- Omitting a qualifier does not establish that a role is unique. -/
theorem multipleOptions :
    roleOK "" "f" ["f","g"] = true ∧ roleOK "" "g" ["f","g"] = true := by
  decide

#guard legacy "s" "TERM_CODE" "term_code"
#guard safe "s" "TERM_CODE" "term_code"
#guard !safe "s" "TOTAL_UNITS" "IS_CURRENT_TERM"
#guard legacy "" "a.b" "b"
#guard !safe "" "a.b" "b"
#guard safe "x.y" "a.b" "A.b"
#guard !legacy "x.y" "a.b" "A.b"
#guard !roleOK "f" "g" ["f","g"]
#guard roleOK "f" "f" ["f","g"]
#guard !roleOK "u" "f" ["f","g"]
#guard roleOK "u" "f" ["f"]
#guard !roleOK "u" "z" ["f"]
#guard !roleOK "" "f" []

end EngineeringJoin
