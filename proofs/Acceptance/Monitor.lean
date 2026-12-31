import AC
set_option autoImplicit false
namespace AC

structure Point (Q F : Type) where
  here : Q
  retired : List F
  commits : Nat
  retries : Nat
  spent : Nat

/-- Independent services. No incoming accept bit or writable history. The
    SQL adapter rechecks the source, edit, migration and receipt separately. -/
structure Services (Q A F : Type) where
  failed : Bool
  analyze : Q → Option (List F)
  current : Point Q F → A → Bool
  edit : Q → A → Bool
  links : Q → A → Bool
  executed : Point Q F → String → Bool

variable {Q A F : Type} [DecidableEq F]
def replay (j : Job Q A) (e : Services Q A F) (p : Point Q F) (old : List F) :
    List A → Option String
  | [] => none
  | a::rest =>
    if p.retries ≥ j.k || p.spent ≥ j.limit then none else
    let retry := fun _ : Unit =>
      replay j e {p with retries := p.retries+1, spent := p.spent+1} old rest
    let t := j.target a
    if !e.current p a then retry () else
    match e.analyze t with
    | none => retry ()
    | some reports =>
      let next := reports.eraseDups
      if next.length ≥ old.length || next.any (fun f => p.retired.contains f) ||
          !e.edit p.here a || !e.links p.here a then retry () else
      let history := p.retired ++ old.filter (fun f => !next.contains f)
      let u : Point Q F := ⟨t,history,p.commits+1,0,p.spent+1⟩
      if !next.isEmpty then replay j e u next rest
      else if j.text t != j.original && e.executed u (j.text t) then some (j.text t)
      else retry ()

def monitor (j : Job Q A) (e : Services Q A F) (offers : List A) : Option String := do
  if !e.failed then none else
    let xs ← e.analyze j.root
    if xs.isEmpty then none else replay j e ⟨j.root,[],0,0,0⟩ xs.eraseDups offers

end AC
