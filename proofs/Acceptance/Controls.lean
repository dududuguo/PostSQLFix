import Top
import Audit
set_option autoImplicit false
namespace AbstractAC.Controls
open Mixed Check

#guard plan checks q t good
#guard !plan checks q b bound
#guard plan checks j b bound && plan checks b t typed && plan checks j t (bound ++ typed)
#guard plan checks q b (added ++ bound) && plan checks b r clash
#guard !plan checks q r (added ++ bound ++ clash)
#guard !plan checks q b (added ++ bound ++ repairedClash)
#guard plan forgetPost q b (added ++ bound ++ repairedClash)
#guard !plan checks q j borrowed && plan pooled q j borrowed
#guard plan checks b t late && !plan checks q t (added ++ bound ++ late)
#guard plan regrant q t (added ++ bound ++ late)
#guard plan omitFilter q dropped tampered && !plan checks q dropped tampered
#guard !plan checks q t [] && !plan checks q j good
#guard batch [one] == some "typed" && batch [partialOffer,finish] == some "typed"
#guard batch [partialOffer] == none && batch [unsafeOffer] == none && batch [lateOffer] == none
#guard batch [unsafeOffer,again] == some "typed" && batch [unsafeOffer,one] == none
#guard batch [unsafeOffer,{lateOffer with clock := 1},{one with clock := 2}] == none
#guard batch [{partialOffer with retained := []},finish] == none
#guard batch [one,unsafeOffer] == some "typed"

/-- Read the declarative contract at every location. No changes list,
    pending queue or calls to the executable local checker. -/
def auth (x : Query) (o : Op) : Bool := by
  exact @decide (spec.grant x o) (by dsimp [spec]; infer_instance)
def permits (x : Query) (o : Op) (l : Loc) : Bool := by
  exact @decide (spec.writable x o l) (by dsimp [spec]; infer_instance)
def effect (x : Query) (o : Op) (y : Query) : Bool := by
  cases o
  · exact @decide (spec.effect x .add y) (by dsimp [spec]; infer_instance)
  · exact @decide (spec.effect x .bind y) (by dsimp [spec]; infer_instance)
  · exact @decide (spec.effect x .cast y) (by dsimp [spec]; infer_instance)
  · exact @decide (spec.effect x .redirect y) (by dsimp [spec]; infer_instance)
  · exact @decide (spec.effect x .preexistingCast y) (by dsimp [spec]; infer_instance)
def preserves (x : Query) (o : Op) (y : Query) : Bool := by
  cases o
  · exact @decide (spec.keep x .add y) (by dsimp [spec]; infer_instance)
  · exact @decide (spec.keep x .bind y) (by dsimp [spec]; infer_instance)
  · exact @decide (spec.keep x .cast y) (by dsimp [spec]; infer_instance)
  · exact @decide (spec.keep x .redirect y) (by dsimp [spec]; infer_instance)
  · exact @decide (spec.keep x .preexistingCast y) (by dsimp [spec]; infer_instance)
def single (root x : Query) (o : Op) (y : Query) :=
  auth root o && effect x o y && preserves x o y &&
  [Loc.source,.owner,.value,.predicate].all fun l =>
    spec.read x l == spec.read y l || permits root o l
def states : List Query :=
  [false,true].flatMap fun a => [false,true].flatMap fun v =>
    [Expr.missing,.bound,.typed].flatMap fun e =>
      [false,true].map fun f => ⟨a,v,e,f⟩
def ops := [Op.add,.bind,.cast,.redirect,.preexistingCast]
def twoStep : Bool :=
  states.all fun x => ops.all fun a => states.all fun y =>
    ops.all fun b' => states.all fun z =>
      plan checks x z [⟨a,y⟩,⟨b',z⟩] ==
        (single x x a y && single x y b' z && preserves x a z)
#guard states.length ^ 3 * ops.length ^ 2 == 345600
#guard twoStep

def different :=
  AC.Audit.drivers.zipIdx.flatMap fun (d,i) =>
    AC.Audit.cases.zipIdx.filterMap fun (xs,k) =>
      if FirstBinding.run d xs == AC.SQL.decideSQL d xs then none else some (i,k)
#guard different.isEmpty
end AbstractAC.Controls
