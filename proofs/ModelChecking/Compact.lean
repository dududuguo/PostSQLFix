import Plans
set_option autoImplicit false
namespace MC.Compact
open AbstractAC Check

section
variable {Q R L : Type} [DecidableEq Q] [DecidableEq R]

/-- Multiplicity of the same obligation cannot affect a universal check.
    Both the pre-state and full rule parameters must be equal. -/
def shrink (d : Draft Q R) := {d with pending := d.pending.eraseDups}
def advance (c : LocalChecks Q R L) (q : Q) (d : Draft Q R) (a : Atom Q R) :=
  (push c q d a).map shrink

def Same (d e : Draft Q R) :=
  d.tip = e.tip ∧ ∀ k, k ∈ d.pending ↔ k ∈ e.pending

/-- Equality of the final optional tip includes rejection. Valid for
    arbitrary operator lists and arbitrary local checks, not just Mixed. -/
theorem simulate (c : LocalChecks Q R L) (q : Q) (xs : Plan Q R)
    (d e : Draft Q R) (h : Same d e) :
    (xs.foldlM (advance c q) d).map Draft.tip =
    (xs.foldlM (push c q) e).map Draft.tip := by
  induction xs generalizing d e with
  | nil => exact congrArg some h.1
  | cons a xs ih =>
    rcases d with ⟨x,u⟩
    rcases e with ⟨y,v⟩
    obtain ⟨hx,hp⟩ := h
    change x = y at hx
    subst y
    change ∀ k, k ∈ u ↔ k ∈ v at hp
    have sameAll : ∀ f : Q × R → Bool,
        ((x,a.op)::u).all f = ((x,a.op)::v).all f := by
      intro f
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_cons, hp]
    simp only [List.foldlM_cons, advance, push, sameAll]
    split
    · apply ih
      exact ⟨rfl, fun k => by simp only [shrink, List.mem_eraseDups, List.mem_cons, hp]⟩
    · rfl

theorem exact (c : LocalChecks Q R L) (q : Q) (xs : Plan Q R) :
    (xs.foldlM (advance c q) (⟨q,[]⟩ : Draft Q R)).map Draft.tip =
      (compile c q xs).map Draft.tip :=
  simulate c q xs _ _ ⟨rfl,fun _ => Iff.rfl⟩
end

open Mixed
structure Point where
  root : Query
  tip : Query
  checksDue : List (Query × Op)
  possible : List Query
  deriving DecidableEq

inductive Action where
  | initial (q : Query)
  | extend (a : Atom Query Op)

def transition : Option Point → Action → Edge (Option Point)
  | none, .initial root => ⟨some ⟨root,root,[],Controls.states⟩,"init",none⟩
  | some p, .extend a =>
    let localOK := Controls.single p.root p.tip a.op a.after
    let expected := localOK && p.possible.contains a.after
    -- Instead of retaining past operations in the oracle, intersect the
    -- sets of all possible future queries satisfying each required effect.
    let verdict := advance checks p.root ⟨p.tip,p.checksDue⟩ a
    if verdict.isSome != expected then ⟨some p,"disagree",some "persistent contract mismatch"⟩
    else match verdict with
    | none => ⟨some p,if localOK then "post" else "deny",none⟩
    | some next =>
      let future := p.possible.filter (Controls.preserves p.tip a.op)
      ⟨some ⟨p.root,next.tip,next.pending,future⟩,"allow",none⟩
  | s, _ => ⟨s,"invalid",some "action outside alphabet"⟩

def model : Model (Option Point) Action where
  name := "compact"
  initial := none
  actions s := if s.isNone then Controls.states.map Action.initial else Plans.alphabet.map Action.extend
  label
    | .initial q => "start-" ++ Plans.describe q
    | .extend a => Plans.opName a.op ++ "-" ++ Plans.describe a.after
  describe
    | none => "initial query selection"
    | some p => s!"tip={Plans.describe p.tip} obligations={p.checksDue.length} possible={p.possible.length}"
  bucket s := match s with
    | none => "_"
    | some p => Plans.describe p.root ++ "/" ++ Plans.describe p.tip
  step := transition
end MC.Compact
