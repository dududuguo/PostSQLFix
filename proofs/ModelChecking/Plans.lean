import Explorer
import Controls
set_option autoImplicit false
namespace MC.Plans
open AbstractAC Mixed

inductive Mutation where
  | none | pool | forget | mint | filter
  deriving DecidableEq, Repr

def checker : Mutation → LocalChecks Query Op Loc
  | .none => checks
  | .pool => pooled
  | .forget => forgetPost
  | .mint => regrant
  | .filter => omitFilter

def opName : Op → String
  | .add => "join"
  | .bind => "bind"
  | .cast => "cast"
  | .redirect => "redirect"
  | .preexistingCast => "late"

def describe (x : Query) : String :=
  let src := if x.joined then "J" else "N"
  let owner := if x.role then "1" else "0"
  let expr := match x.expr with | .missing => "M" | .bound => "B" | .typed => "T"
  src ++ owner ++ expr ++ (if x.filter then "F" else "X")

def alphabet : Script :=
  Controls.ops.flatMap fun o => Controls.states.map fun y => ⟨o,y⟩

/-- A distinct reference checker uses all four declarative locations and
    walks the earlier snapshots. It never reads the implementation queue. -/
def remains (atQ : Query) (tgt : Query) : Script → Bool
  | [] => true
  | x::xs => Controls.preserves atQ x.op tgt && remains x.after tgt xs

def step (kind : Mutation) (p : Script) (a : Atom Query Op) : Edge Script :=
  let x := PlanSpec.last q p
  let extended := p ++ [a]
  let localOK := Controls.single q x a.op a.after
  let preserved := remains q a.after p
  let expected := localOK && preserved
  let actual := Check.plan (checker kind) q a.after extended
  let event := if actual then "allow" else if localOK then "post" else "deny"
  let err := if actual == expected then none
    else if !actual then some "valid plan rejected"
    else if !preserved then some "earlier postcondition lost"
    else if !Controls.auth q a.op then some "permission minted from an intermediate state"
    else if !Controls.effect x a.op a.after then some "precondition or local effect violated"
    else some "write outside this operator's scope"
  -- A denied extension contributes no intermediate state to the next draft.
  ⟨if actual then extended else p,event,err⟩

def model (kind : Mutation) : Model Script (Atom Query Op) where
  name := match kind with
    | .none => "plans"
    | .pool => "plans-pool"
    | .forget => "plans-forget"
    | .mint => "plans-mint"
    | .filter => "plans-filter"
  initial := []
  actions _ := alphabet
  label a := opName a.op ++ "-" ++ describe a.after
  describe p := s!"tip={describe (PlanSpec.last q p)} obligations={p.length}"
  bucket p := s!"{p.length}/{describe (PlanSpec.last q p)}"
  step := step kind
end MC.Plans
