import Std

/- FK retry guidance only. The existing FK constructor supplies a finite list
   of frame-checked edits of the committed SQL. Keys stand for equality classes
   under the MySQL token key, not hashes. Parsing, rendering, and static checks
   are discharged separately by the adapter. This is not a commit rule. -/
set_option autoImplicit false

namespace FKRetry

abbrev Site := Nat × String × String × String

structure Call where
  enabled : Bool
  retry : Nat
  current : String
  committed : String
  intact : Bool
  site : Site
  paths : List String
  sourceKey : Nat
  accepted : List Nat
  rejected : List Nat
  deriving Repr

structure OptionSQL where
  site : Site
  via : String
  stateKey : Nat
  pending : List Nat
  deriving DecidableEq, Repr

/-- Requirements on an answer shown as a concrete example. An intact
    diagnostic snapshot is independent of equality of the SQL text. -/
def CanShow (q : Call) (p : OptionSQL) : Prop :=
  q.enabled = true ∧ 0 < q.retry ∧ q.current = q.committed ∧ q.intact = true ∧
  p.site = q.site ∧ p.via ∈ q.paths.take 3 ∧ p.stateKey ≠ q.sourceKey ∧
  p.stateKey ∉ q.accepted ∧ p.stateKey ∉ q.rejected ∧ p.pending = []

def active (q : Call) : Bool :=
  q.enabled && decide (q.retry > 0) && (q.committed == q.current) && q.intact

def passes (q : Call) (p : OptionSQL) : Bool :=
  (q.site == p.site) && (q.paths.take 3).contains p.via &&
  !(q.sourceKey :: q.accepted ++ q.rejected).contains p.stateKey && p.pending.isEmpty

/-- The candidate list is supplied in constructor order. Only the first
    three entries that satisfy the checks may become examples. -/
def select (q : Call) (xs : List OptionSQL) : List OptionSQL :=
  if active q then (xs.filter (passes q)).take 3 else []

theorem decision (q : Call) (p : OptionSQL) :
    active q && passes q p ↔ CanShow q p := by
  simp [active, passes, CanShow, ne_eq, and_assoc,
    eq_comm (a := q.committed), eq_comm (a := q.site)]

theorem ordered (q : Call) (xs : List OptionSQL) : (select q xs).Sublist xs := by
  unfold select
  split
  · exact (List.take_sublist _ _).trans List.filter_sublist
  · exact List.nil_sublist _

theorem bounded (q : Call) (xs : List OptionSQL) : (select q xs).length ≤ 3 := by
  unfold select
  split
  · exact List.length_take_le _ _
  · simp

theorem sound (q : Call) (xs : List OptionSQL) (p : OptionSQL)
    (shown : p ∈ select q xs) : p ∈ xs ∧ CanShow q p := by
  refine ⟨(ordered q xs).subset shown, (decision q p).mp ?_⟩
  unfold select at shown
  split at shown
  · rename_i h
    have m := List.mem_filter.mp (List.mem_of_mem_take shown)
    exact Bool.and_eq_true_iff.mpr ⟨h,m.2⟩
  · simp at shown

theorem fallbackIff (q : Call) (xs : List OptionSQL) :
    select q xs = [] ↔ ∀ p ∈ xs, ¬CanShow q p := by
  constructor
  · intro empty p hm hp
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ((decision q p).mpr hp)
    have m : p ∈ xs.filter (passes q) := List.mem_filter.mpr ⟨hm,b⟩
    rw [select,if_pos a] at empty
    cases e : xs.filter (passes q) with
    | nil => rw [e] at m; simp at m
    | cons y ys => rw [e] at empty; simp at empty
  · intro no
    by_cases h : select q xs = []
    · exact h
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ h
    exact False.elim (no p (sound q xs p hp).1 (sound q xs p hp).2)

theorem untouchedFirst (q : Call) (xs : List OptionSQL) (h : q.retry = 0) :
    select q xs = [] := by
  simp [select,active,h]

theorem invalidSnapshot (q : Call) (xs : List OptionSQL)
    (h : q.committed ≠ q.current ∨ q.intact = false) :
    select q xs = [] := by
  rcases h with ne|bad
  · simp [select,active,ne]
  · simp [select,active,bad]

theorem fresh (q : Call) (xs : List OptionSQL) (p : OptionSQL)
    (h : p ∈ select q xs) :
    p.stateKey ∉ q.sourceKey :: q.accepted ++ q.rejected := by
  obtain ⟨_,_,_,_,_,_,ne,a,r,_⟩ := (sound q xs p h).2
  simp [ne,a,r]

theorem exactGrant (q : Call) (xs : List OptionSQL) (p : OptionSQL)
    (h : p ∈ select q xs) :
    p.site = q.site ∧ p.via ∈ q.paths.take 3 ∧ p.pending = [] := by
  obtain ⟨_,_,_,_,e,v,_,_,_,c⟩ := (sound q xs p h).2
  exact ⟨e,v,c⟩

/-- A larger refusal history cannot enable an otherwise impossible menu.
    Individual members are not monotone under a cap. -/
theorem moreRejections (q : Call) (xs : List OptionSQL) (more : List Nat)
    (empty : select q xs = []) :
    select {q with rejected := more ++ q.rejected} xs = [] := by
  apply (fallbackIff _ _).mpr
  intro p hm hp
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := hp
  apply (fallbackIff _ _).mp empty p hm
  exact ⟨a,b,c,d,e,f,g,h,fun m => i (List.mem_append_right more m),j⟩

def testCall : Call :=
  ⟨true,2,"q","q",true,(1,"i.x","category","x"),["direct","bridge","next","hidden"],0,[1],[2]⟩
def draft (n : Nat) : OptionSQL := ⟨testCall.site,"bridge",n,[]⟩
#guard select testCall [draft 0, draft 1, draft 2, draft 3] == [draft 3]
#guard select testCall [{draft 4 with via := "hidden"}, {draft 5 with pending := [4]}] == []
#guard select testCall [draft 3,draft 4,draft 5,draft 6] == [draft 3,draft 4,draft 5]
#guard select {testCall with rejected := [2,3]} [draft 3,draft 4,draft 5,draft 6] ==
  [draft 4,draft 5,draft 6]

def matrix : IO Unit := do
  for mask in [:256] do
    for state in [:4] do
      let q := {testCall with
                enabled := mask.testBit 0, retry := if mask.testBit 1 then 2 else 0,
                current := if mask.testBit 2 then "q" else "changed", intact := mask.testBit 3}
      let p := {draft state with
                site := (if mask.testBit 4 then 1 else 0, "i.x",
                         if mask.testBit 5 then "category" else "outside", "x"),
                via := if mask.testBit 6 then "bridge" else "hidden",
                pending := if mask.testBit 7 then [] else [3]}
      IO.println s!"fk_retry {mask} {state} {!(select q [p]).isEmpty}"
  for mask in [:64] do
    let xs := (List.range 6).map fun i =>
      {draft (3+i) with pending := if mask.testBit i then [] else [7]}
    let chosen := (select testCall xs).map (fun d => toString d.stateKey)
    IO.println s!"fk_order {mask} {String.join chosen}"
end FKRetry
