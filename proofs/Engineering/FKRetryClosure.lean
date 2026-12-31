import FKRetry

/- Preview-only recovery of ON edits. The normal ballot is immutable. The two
   frame predicates are independent inputs from the existing checker. No
   monotonicity of either frame and no accuracy of the syntactic hint are
   assumed. Remaining diagnostics come from reanalysis of the actual SQL. -/
set_option autoImplicit false
namespace FKRetryClosure
open FKRetry

structure Trial where
  sql : OptionSQL
  predicted : Bool
  ordinaryFrame : Bool
  closingFrame : Bool
  deriving DecidableEq, Repr

def oldPass (x : Trial) : Bool :=
  if x.predicted then x.closingFrame else x.ordinaryFrame

def menu (xs : List Trial) : List Trial := (xs.filter oldPass).take 8

def inspectAgain (onSite : Bool) (ordinary : List Trial) : Bool :=
  onSite && ordinary.isEmpty

def exactPass (x : Trial) : Bool :=
  x.sql.pending.isEmpty && x.closingFrame

def pool (onSite : Bool) (xs : List Trial) : List Trial :=
  if inspectAgain onSite (menu xs)
  then (xs.filter exactPass).take 8
  else menu xs

def previews (q : Call) (onSite : Bool) (xs : List Trial) : List OptionSQL :=
  FKRetry.select q ((pool onSite xs).map Trial.sql)

/-- An early false negative is a failed *ordinary* screen whose complete
    draft has no remaining obligation and passes the closing frame. -/
def Missed (x : Trial) : Prop :=
  x.predicted = false ∧ x.ordinaryFrame = false ∧
  x.sql.pending = [] ∧ x.closingFrame = true

theorem noMenu (xs : List Trial) :
    menu xs = [] ↔ ∀ x ∈ xs, oldPass x = false := by
  constructor
  · intro h x hx
    have none : xs.filter oldPass = [] := by
      cases e : xs.filter oldPass with
      | nil => rfl
      | cons y ys => simp [menu,e] at h
    cases e : oldPass x with
    | false => rfl
    | true =>
      have h1 : x ∈ xs.filter oldPass := List.mem_filter.mpr ⟨hx,e⟩
      simp [none] at h1
  · intro none
    have empty : xs.filter oldPass = [] := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil _ ne
      have h := List.mem_filter.mp mem
      have yes := h.2
      rw [none x h.1] at yes
      contradiction
    simp [menu,empty]

theorem noDisplacement (xs : List Trial) (onSite : Bool)
    (prior : menu xs ≠ [] ∨ onSite = false) : pool onSite xs = menu xs := by
  rcases prior with nonempty|off
  · simp [pool,inspectAgain,nonempty]
  · simp [pool,inspectAgain,off]

theorem order (xs : List Trial) (onSite : Bool) : (pool onSite xs).Sublist xs := by
  unfold pool
  split
  · exact (List.take_sublist _ _).trans List.filter_sublist
  · exact (List.take_sublist _ _).trans List.filter_sublist

theorem bounded (xs : List Trial) (onSite : Bool) : (pool onSite xs).length ≤ 8 := by
  unfold pool menu
  split <;> exact List.length_take_le _ _

theorem exactScreen (xs : List Trial) (absent : menu xs = [])
    (x : Trial) (h : x ∈ xs) : exactPass x = true ↔ Missed x := by
  have earlier := (noMenu xs).mp absent x h
  cases e : x.predicted <;> simp [oldPass,e] at earlier <;>
    simp [exactPass,Missed,e,earlier]

theorem recovery (xs : List Trial) (absent : menu xs = []) (x : Trial)
    (h : x ∈ pool true xs) : x ∈ xs ∧ Missed x := by
  have h0 := (order xs true).subset h
  simp only [pool,inspectAgain,absent, List.isEmpty_nil, Bool.and_self, if_true] at h
  exact ⟨h0,(exactScreen xs absent x h0).mp (List.mem_filter.mp (List.mem_of_mem_take h)).2⟩

theorem recoveryExists (xs : List Trial) (absent : menu xs = []) :
    pool true xs ≠ [] ↔ ∃ x ∈ xs, Missed x := by
  constructor
  · intro h
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨x,recovery xs absent x m⟩
  · rintro ⟨x,h,m⟩ empty
    have inside : x ∈ xs.filter exactPass :=
      List.mem_filter.mpr ⟨h,(exactScreen xs absent x h).mpr m⟩
    cases e : xs.filter exactPass with
    | nil => simp [e] at inside
    | cons y ys => simp [pool,inspectAgain,absent,e] at empty

theorem displayed (xs : List Trial) (q : Call) (p : OptionSQL)
    (absent : menu xs = []) (h : p ∈ previews q true xs) :
    CanShow q p ∧ ∃ x ∈ xs, x.sql = p ∧ Missed x := by
  have m := sound q ((pool true xs).map Trial.sql) p h
  obtain ⟨x,hx,e⟩ := List.mem_map.mp m.1
  have v := recovery xs absent x hx
  exact ⟨m.2,x,v.1,e,v.2⟩

theorem first (xs : List Trial) (q : Call) (onSite : Bool) (h : q.retry = 0) :
    previews q onSite xs = [] := untouchedFirst _ _ h

def exampleTrial (m : Nat) : Trial :=
  ⟨{draft (m+3) with pending := if m.testBit 0 then [] else [1]},
    m.testBit 1,m.testBit 2,m.testBit 3⟩
#guard pool true [exampleTrial 9] == [exampleTrial 9]
#guard pool false [exampleTrial 9] == []
#guard pool true [exampleTrial 8] == []
#guard pool true [exampleTrial 9,exampleTrial 5] == [exampleTrial 5]
#guard previews {testCall with rejected := [12]} true [exampleTrial 9] == []

def matrix : IO Unit := do
  for onSite in [false,true] do
    for a in [:16] do
      for b in [:16] do
        let xs := [exampleTrial a,exampleTrial b]
        let codes := (pool onSite xs).map (fun x => toString x.sql.stateKey)
        IO.println s!"revisit {onSite} {a} {b} {String.intercalate "," codes}"
end FKRetryClosure
