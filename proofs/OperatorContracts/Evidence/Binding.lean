import Evidence.Gate
set_option autoImplicit false
namespace Evidence.Binding
open Suite

/- Group occurrences of the same broken qualifier in one block.
   Each occurrence uses its own ON prefix and lexical environment.
   A source identity is (role, origin), not just a column spelling. -/
structure Use where
  chain : Chain
  ref : Ref
  deriving DecidableEq, Lean.FromJson
structure Owner where
  role : String
  origin : String
  deriving DecidableEq, Lean.ToJson
def owner (s : Source) : Owner := ⟨s.role,s.origin⟩
def fits (u : Use) (o : Owner) :=
  o.role != "" && match resolve u.chain ⟨o.role,u.ref.col⟩ with
    | .found 0 s => owner s == o
    | _ => false
def choicesAt (u : Use) :=
  (((u.chain.headD []).map owner).filter (fits u)).eraseDups
def shared : List Use → List Owner
  | [] => []
  | u::us => (choicesAt u).filter fun o => us.all fun v => fits v o
def Eligible (us : List Use) (o : Owner) :=
  us ≠ [] ∧ o.role ≠ "" ∧ ∀ u ∈ us, ∃ s,
    resolve u.chain ⟨o.role,u.ref.col⟩ = .found 0 s ∧ owner s = o

/- Never rewrite an already bound, ambiguous or bare reference.
   Missing and hidden are both faults. This only proposes a binding.
   JOIN-role changes must still pass Auth.gate. -/
def broken (u : Use) :=
  u.ref.role != "" && match resolve u.chain u.ref with
  | .absent | .hidden _ => true
  | _ => false
def coherent (us : List Use) := us.all fun u =>
  broken u && us.all fun v => v.ref.role == u.ref.role
def propose (us : List Use) :=
  if coherent us then match shared us with
  | [o] => some o
  | _ => none
  else none

structure Goals : Prop where
  localExact : ∀ u o, o ∈ choicesAt u ↔ Eligible [u] o
  intersection : ∀ us o, o ∈ shared us ↔ Eligible us o
  distinct : ∀ us, (shared us).Nodup
  distributed : ∀ us vs, us ≠ [] → vs ≠ [] → ∀ o,
    o ∈ shared (us ++ vs) ↔ o ∈ shared us ∧ o ∈ shared vs
  unique : ∀ us o, propose us = some o ↔ coherent us = true ∧ Eligible us o ∧
    ∀ p, Eligible us p → p = o
  orderFree : ∀ us vs, List.Perm us vs → propose us = propose vs
  duplicate : ∀ us u, u ∈ us → propose (u::us) = propose us
  monotone : ∀ us vs o p, propose us = some o → us ⊆ vs → propose vs = some p → o = p
  stop : ∀ us (u : Use), u ∈ us → (u.ref.role = "" ∨
    (∃ d s, resolve u.chain u.ref = .found d s) ∨
    (∃ d, resolve u.chain u.ref = .ambiguous d)) → propose us = none
  preserve : ∀ us o, propose us = some o → ∀ u ∈ us,
    ∃ s, resolve u.chain ⟨o.role,u.ref.col⟩ = .found 0 s ∧ s.origin = o.origin ∧
      u.ref.col ∈ s.cols ∧ u.ref.role ≠ o.role
  earlyAmbiguity : ∃ u v o, (choicesAt u).length ≥ 2 ∧ (choicesAt v).length ≥ 2 ∧
    propose [u,v] = some o
  aliasCollision : ∃ u v o p, propose [u] = some o ∧ propose [v] = some p ∧
    o.role = p.role ∧ o.origin ≠ p.origin ∧ coherent [u,v] ∧ propose [u,v] = none
end Evidence.Binding
