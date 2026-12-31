/-!
Configured MySQL function renames in validation/mysql_rules.py (`_renames`).

A call is the token sequence of one unqualified or qualified function call.
`Builtin` states, independently of any repair decision, which sequences MySQL
reads as a call of a built-in aggregate with a given signature. `decide` is the
executable contract for the Python rule and `legacy` is the j07 behavior.

External premises, not proved here:
* the signatures (VARIANCE, VAR_POP and VAR_SAMP take neither DISTINCT nor *),
* IGNORE_SPACE is off, so the opening parenthesis must touch the name,
* tokenization, and the classification of an argument as `plain`.
-/
set_option autoImplicit false
namespace MySQLFunctionRewrite

/-- Text between the function name and its opening parenthesis. -/
inductive Gap where
  | none | space | comment
  deriving Repr, DecidableEq

/-- How the call names its function. Only `bare` can denote a built-in. -/
inductive Naming where
  | bare | quoted | qualified
  deriving Repr, DecidableEq

/-- Argument list, keeping an identity for each expression. `other` is any form
that is not a single expression, for example an alias or an inner ORDER BY. -/
inductive Args where
  | plain (e : Nat)
  | distinct (e : Nat)
  | star
  | other (e : Nat)
  | empty
  | many (es : List Nat)
  deriving Repr, DecidableEq

structure Call where
  naming : Naming
  name : String
  gap : Gap
  args : Args
  deriving Repr, DecidableEq

structure Signature where
  name : String
  distinct : Bool
  star : Bool
  deriving Repr, DecidableEq

/-- MySQL reads the call as the built-in aggregate `s`. -/
inductive Builtin (s : Signature) : Call → Prop where
  | plain (e : Nat) : Builtin s ⟨.bare, s.name, .none, .plain e⟩
  | distinct (e : Nat) (h : s.distinct = true) :
      Builtin s ⟨.bare, s.name, .none, .distinct e⟩
  | star (h : s.star = true) : Builtin s ⟨.bare, s.name, .none, .star⟩

/-- `diagnose` keeps the violation without prescribing an edit. -/
inductive Decision where
  | ignore
  | diagnose
  | edit (result : Call)
  deriving Repr, DecidableEq

/-- One argument slot. Calls of another arity may be an unrelated function. -/
def Args.unary : Args → Bool
  | .empty | .many _ => false
  | _ => true

def fits (s : Signature) : Args → Bool
  | .plain _ => true
  | .distinct _ => s.distinct
  | .star => s.star
  | _ => false

/-- The call names the configured source function. -/
def hit (source : String) (c : Call) : Bool :=
  c.naming == .bare && c.name == source && c.args.unary

def decide (source : String) (target : Signature) (c : Call) : Decision :=
  if hit source c then
    if c.gap != .comment && fits target c.args then
      .edit { c with name := target.name, gap := .none }
    else .diagnose
  else .ignore

/-- j07 replaced the name token and inspected neither the gap nor the argument. -/
def legacy (source : String) (target : Signature) (c : Call) : Decision :=
  if hit source c then .edit { c with name := target.name } else .ignore

/-- Every prescribed edit is a call of the configured built-in, with the
arguments untouched. -/
theorem edit_sound (source : String) (target : Signature) (c r : Call)
    (h : decide source target c = .edit r) :
    Builtin target r ∧ r.args = c.args ∧ c.naming = .bare ∧ c.name = source := by
  unfold decide at h
  split at h
  · rename_i hh
    simp only [hit, Bool.and_eq_true, beq_iff_eq] at hh
    split at h
    · rename_i hf
      simp only [Bool.and_eq_true] at hf
      cases h
      refine ⟨?_, rfl, hh.1.1, hh.1.2⟩
      rcases c with ⟨naming, name, gap, args⟩
      obtain ⟨⟨rfl, _⟩, _⟩ := hh
      cases args with
      | plain e => exact .plain e
      | distinct e => exact .distinct e hf.2
      | star => exact .star hf.2
      | other e => simp [fits] at hf
      | empty => simp [fits] at hf
      | many es => simp [fits] at hf
    · cases h
  · cases h

/-- An edit is withheld only if a comment intervenes or no renaming that keeps
the arguments is a call of the built-in. -/
theorem withheld_only_if_needed (source : String) (target : Signature) (c : Call)
    (h : decide source target c = .diagnose) :
    c.gap = .comment ∨
      ∀ r : Call, r.args = c.args → ¬ Builtin target r := by
  unfold decide at h
  split at h
  · split at h
    · cases h
    · rename_i hf
      by_cases hg : c.gap = .comment
      · exact .inl hg
      · right
        intro r hr hb
        apply hf
        cases hb <;> simp_all [← hr, fits]
  · cases h

/-- The diagnosis itself is unchanged. Withholding an edit never hides a fault. -/
theorem diagnosis_preserved (source : String) (target : Signature) (c : Call) :
    decide source target c = .ignore ↔ legacy source target c = .ignore := by
  unfold decide legacy
  split
  · split <;> simp
  · simp

/-- Every edit of j07 that already produced the built-in is reproduced. -/
theorem valid_legacy_edit_kept (source : String) (target : Signature) (c r : Call)
    (h : legacy source target c = .edit r) (hb : Builtin target r) :
    decide source target c = .edit r := by
  rcases c with ⟨naming, name, gap, args⟩
  by_cases hh : hit source ⟨naming, name, gap, args⟩
  · simp only [legacy, hh, if_true, Decision.edit.injEq] at h
    subst h
    cases hb <;> simp_all [decide, fits]
  · simp [legacy, hh] at h

/-- A quoted or qualified name denotes a stored or loadable function. -/
theorem stored_function_ignored (source : String) (target : Signature) (c : Call)
    (h : c.naming ≠ .bare) : decide source target c = .ignore := by
  simp [decide, hit, h]

def variance : Signature := ⟨"VARIANCE", false, false⟩
def average : Signature := ⟨"AVG", true, false⟩

/-- Counterexamples to the j07 rule: it prescribes calls that are not built-ins. -/
theorem legacy_unsound :
    ∀ c ∈ [Call.mk .bare "VAR" .none (.distinct 0), ⟨.bare, "VAR" , .none, .star⟩,
           ⟨.bare, "VAR", .space, .plain 0⟩, ⟨.bare, "VAR", .comment, .plain 0⟩],
      ∃ r, legacy "VAR" variance c = .edit r ∧ ¬ Builtin variance r := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, by intro h; cases h <;> contradiction⟩

#guard decide "VAR" variance ⟨.bare, "VAR", .none, .plain 0⟩ ==
  .edit ⟨.bare, "VARIANCE", .none, .plain 0⟩
#guard decide "VAR" variance ⟨.bare, "VAR", .space, .plain 0⟩ ==
  .edit ⟨.bare, "VARIANCE", .none, .plain 0⟩
#guard decide "VAR" variance ⟨.bare, "VAR", .none, .distinct 0⟩ == .diagnose
#guard decide "OLDAVG" average ⟨.bare, "OLDAVG", .none, .distinct 0⟩ ==
  .edit ⟨.bare, "AVG", .none, .distinct 0⟩
#guard decide "VAR" variance ⟨.quoted, "VAR", .none, .plain 0⟩ == .ignore

/-! Expected decisions for the Python comparison. Python renders each call. -/

def Gap.key : Gap → String
  | .none => "none" | .space => "space" | .comment => "comment"

def Naming.key : Naming → String
  | .bare => "bare" | .quoted => "quoted" | .qualified => "qualified"

def Args.key : Args → String
  | .plain _ => "plain" | .distinct _ => "distinct" | .star => "star"
  | .other _ => "other" | .empty => "empty" | .many _ => "many"

def Decision.key : Decision → String
  | .ignore => "ignore\t-\t-" | .diagnose => "diagnose\t-\t-"
  | .edit r => s!"edit\t{r.name}\t{r.gap.key}"

def signatures : List (String × Signature) :=
  [("VAR", variance), ("VARIANCE_POP", ⟨"VAR_POP", false, false⟩),
   ("VARIANCE_SAMP", ⟨"VAR_SAMP", false, false⟩), ("OLDAVG", average),
   ("OLDCOUNT", ⟨"COUNT", true, true⟩)]

def table : List String :=
  signatures.flatMap fun (source, target) =>
    [Naming.bare, .quoted, .qualified].flatMap fun naming =>
      [Gap.none, .space, .comment].flatMap fun gap =>
        [Args.plain 0, .distinct 0, .star, .other 0, .empty, .many [0, 1]].map fun args =>
          "\t".intercalate [source, target.name, naming.key, gap.key, args.key,
            (decide source target ⟨naming, source, gap, args⟩).key]

#guard table.length == 270

end MySQLFunctionRewrite
