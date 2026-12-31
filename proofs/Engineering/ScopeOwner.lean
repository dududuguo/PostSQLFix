import Std

/- A menu per occurrence, computed before ranking or truncation.
Roles are local identifiers. SQL scope resolution is an adapter obligation. -/
set_option autoImplicit false
namespace ScopeOwner

def common (roles : List Nat) (menus : List (List Nat)) : List Nat :=
  roles.filter fun r => menus.all fun m => m.contains r

def pick (safe : Bool) (rs : List Nat) (ms : List (List Nat)) : Option Nat :=
  if safe && !ms.isEmpty then
    match common rs ms with
    | [x] => some x
    | _ => none
  else none

theorem exact (safe : Bool) (rs : List Nat) (ms : List (List Nat)) (x : Nat) :
    pick safe rs ms = some x ↔ safe ∧ ms ≠ [] ∧ common rs ms = [x] := by
  cases safe
  · simp [pick]
  cases ms with
  | nil => simp [pick]
  | cons m rest =>
    simp [pick]
    generalize common rs (m :: rest) = ys
    match ys with
    | [] => simp
    | [_] => simp
    | _::_::_ => simp

theorem covers (rs : List Nat) (ms : List (List Nat)) (r : Nat) :
    r ∈ common rs ms ↔ r ∈ rs ∧ ∀ m ∈ ms, r ∈ m := by
  simp [common,List.all_eq_true]

theorem unique (b : Bool) (rs : List Nat) (ms : List (List Nat)) (x : Nat)
    (h : pick b rs ms = some x) (y : Nat) :
    (y ∈ rs ∧ ∀ m ∈ ms, y ∈ m) ↔ y = x := by
  rw [← covers, ((exact b rs ms x).mp h).2.2]
  simp

structure Ref where
  block : Nat
  role : Nat
  name : Nat
  deriving DecidableEq

def change (block bad dest : Nat) (c : Ref) :=
  if c.block = block ∧ c.role = bad then {c with role := dest} else c

theorem frame (block bad dest : Nat) (c : Ref) :
    (change block bad dest c).name = c.name ∧
    (change block bad dest c).block = c.block ∧
    (c.block ≠ block ∨ c.role ≠ bad → change block bad dest c = c) := by
  unfold change
  split <;> simp_all

theorem uniform (block bad dest : Nat) (xs : List Ref) (c : Ref)
    (h : c ∈ xs) (hb : c.block = block) (hr : c.role = bad) :
    {c with role := dest} ∈ xs.map (change block bad dest) := by
  exact List.mem_map.mpr ⟨c,h,by simp [change,hb,hr]⟩

def dump : IO Unit := do
  let opts := [[],[0],[1],[0,1]]
  for b in [false,true] do
    for x in opts do
      for y in opts do
        for z in opts do
          let code := fun (m : List Nat) => (if m.contains 0 then 1 else 0) + (if m.contains 1 then 2 else 0)
          IO.println s!"{b} {code x} {code y} {code z} {(pick b [0,1] [x,y,z]).getD 2}"

/- A sibling declaring the missing role can veto an otherwise unique match.
   A witness records the physical source and its role count, or none if opaque. -/
def agree (dest : Option Nat) (siblings : List (Option (Nat × Nat))) : Bool :=
  siblings.all fun w => match dest, w with
    | some d, some (t,n) => d == t && n == 1
    | _, _ => false

theorem sibling (dest : Option Nat) (ws : List (Option (Nat × Nat)))
    (roles : List Nat) (ms : List (List Nat)) (x : Nat)
    (h : pick (agree dest ws) roles ms = some x) (w : Option (Nat × Nat)) (hw : w ∈ ws) :
    ∃ t, dest = some t ∧ w = some (t,1) := by
  have a := ((exact _ _ _ _).mp h).1
  have k := (List.all_eq_true.mp a) w hw
  cases dest <;> cases w <;> simp_all
  exact Prod.ext rfl k.2

#guard !agree (some 1) [some (2,1)]
#guard !agree (some 1) [some (1,2)]
#guard agree (some 1) [some (1,1)]
#print axioms sibling
#print axioms exact
#print axioms covers
#print axioms unique
#print axioms frame
#print axioms uniform
end ScopeOwner
