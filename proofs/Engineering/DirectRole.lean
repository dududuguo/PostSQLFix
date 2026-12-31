import Std
set_option autoImplicit false
namespace DirectRole

/- Scope, role and occurrence group are assigned by the SQL adapter.
   Evidence must be exhaustive at that site before menu truncation.
   A profiled key is a proposal on this snapshot, not a declared FK. -/
abbrev Site := Nat × Nat × Nat
inductive Mode where
  | owner | endpoint | addSource
  deriving DecidableEq, Repr
structure Edit where
  site : Site
  mode : Mode
  value : Nat
  deriving DecidableEq
structure Evidence where
  writable : Bool
  visible : Bool
  complete : Bool
  stable : Bool
  anchored : Bool
  matched : Nat
  rows : Nat

def allowed (m : Mode) (e : Evidence) : Bool :=
  e.writable && e.visible && e.complete && e.stable &&
  match m with
  | .owner => true
  | .endpoint => e.anchored && decide (0 < e.rows) && e.matched == e.rows
  | .addSource => false

def pick (s : Site) (e : Evidence) (xs : List Edit) : Option Edit :=
  match xs with
  | [x] => if x.site == s && allowed x.mode e then some x else none
  | _ => none

theorem exactPick (s : Site) (e : Evidence) (xs : List Edit) (x : Edit) :
    pick s e xs = some x ↔ xs = [x] ∧ x.site = s ∧ allowed x.mode e = true := by
  match xs with
  | [] => simp [pick]
  | [a] => by_cases h : a = x
           · subst a; simp [pick]
           · simp [pick,h]
  | _::_::_ => simp [pick]

theorem guard (s : Site) (e : Evidence) (xs : List Edit) (x : Edit)
    (h : pick s e xs = some x) :
    e.writable ∧ e.visible ∧ e.complete ∧ e.stable ∧ x.mode ≠ .addSource := by
  have ha := ((exactPick s e xs x).mp h).2.2
  cases hm : x.mode <;> simp [hm,allowed] at ha ⊢ <;> grind

theorem endpoint (s : Site) (e : Evidence) (xs : List Edit) (x : Edit)
    (h : pick s e xs = some x) (hm : x.mode = .endpoint) :
    e.anchored ∧ 0 < e.rows ∧ e.matched = e.rows := by
  have ha := ((exactPick s e xs x).mp h).2.2
  simp [hm,allowed] at ha
  grind

def write (q : Site → Nat) (x : Edit) (t : Site) : Nat :=
  if t = x.site then x.value else q t

theorem frame (s : Site) (e : Evidence) (xs : List Edit) (x : Edit)
    (h : pick s e xs = some x) (q : Site → Nat) (t : Site) (ne : t ≠ s) :
    write q x t = q t := by
  simp [write, ((exactPick s e xs x).mp h).2.1,ne]

theorem commute (q : Site → Nat) (a b : Edit) (h : a.site ≠ b.site) :
    write (write q a) b = write (write q b) a := by
  funext t
  by_cases ht : t = a.site
  · subst t; simp [write,h]
  · simp [write,ht]

def dump : IO Unit := do
  for m in [Mode.owner,.endpoint,.addSource] do
    for w in [false,true] do
     for v in [false,true] do
      for c in [false,true] do
       for f in [false,true] do
        for a in [false,true] do
         for pair in [(0,0),(0,2),(1,2),(2,2)] do
          for n in [0,1,2] do
           let e : Evidence := ⟨w,v,c,f,a,pair.1,pair.2⟩
           let s : Site := (1,2,3)
           let xs := List.replicate n (Edit.mk s m 1)
           IO.println s!"{repr m} {w} {v} {c} {f} {a} {pair.1} {pair.2} {n} {(pick s e xs).isSome}"

#print axioms exactPick
#print axioms guard
#print axioms endpoint
#print axioms frame
#print axioms commute
end DirectRole
