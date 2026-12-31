import Std

namespace SourceExtension

-- One element of hits is a matched row. The projected field may be SQL NULL.
-- Preserve duplicate physical inputs by position, not by distinct row value.
abbrev Row := Nat
abbrev Cell := Option Nat
abbrev Bag := List (Row × List Cell)
abbrev Lookup := Row → List Cell

def values (h : Lookup) (r : Row) : List Cell :=
  match h r with
  | [] => [none]
  | vs => vs

def attach (h : Lookup) (b : Bag) : Bag :=
  b.flatMap fun (r, a) => (values h r).map fun v => (r, v :: a)

def extend (hs : List Lookup) (b : Bag) : Bag := hs.foldl (fun a h => attach h a) b
def ids (b : Bag) := b.map Prod.fst

theorem lower (h : Lookup) (b : Bag) : b.length ≤ (attach h b).length := by
  induction b with
  | nil => simp [attach]
  | cons p b ih =>
    obtain ⟨r,a⟩ := p
    have positive : 0 < (values h r).length := by unfold values; cases h r <;> simp
    simp only [attach,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at *
    omega

theorem measured (h : Lookup) (b : Bag) :
    (attach h b).length = b.length ↔ ∀ r ∈ ids b, (h r).length ≤ 1 := by
  induction b with
  | nil => simp [attach,ids]
  | cons p b ih =>
    obtain ⟨r,a⟩ := p
    have lb := lower h b
    have step : (attach h ((r,a)::b)).length = (values h r).length + (attach h b).length :=
      by simp [attach]
    rw [step]
    have eq : ids ((r,a)::b) = r :: ids b := rfl
    rw [eq,List.forall_mem_cons,← ih,List.length_cons]
    unfold values
    cases h r <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem project (h : Lookup) (b : Bag) (w : ∀ r ∈ ids b, (h r).length ≤ 1) :
    ids (attach h b) = ids b := by
  induction b with
  | nil => rfl
  | cons p b ih =>
    obtain ⟨r,a⟩ := p
    have head := w r (by simp [ids])
    have tail := ih fun t ht => w t (by simp only [ids,List.map_cons];exact .tail _ ht)
    have step : attach h ((r,a)::b) =
        ((values h r).map fun v => (r,v::a)) ++ attach h b := by simp [attach]
    rw [step]
    unfold ids at *
    cases e : h r with
    | nil => simp [values,e,tail]
    | cons x xs =>
      have hx : xs = [] := by simp [e] at head;exact head
      simp [values,e,hx,tail]

-- Each dimension is profiled against the original role. The keys of later
-- lookups refer only to that role and never to a newly introduced field.
theorem compose (hs : List Lookup) (b : Bag)
    (ok : ∀ h ∈ hs, ∀ r ∈ ids b, (h r).length ≤ 1) :
    ids (extend hs b) = ids b := by
  induction hs generalizing b with
  | nil => rfl
  | cons h hs ih =>
    have hp := project h b (ok h (by simp))
    have rest : ∀ t ∈ hs, ∀ r ∈ ids (attach h b), (t r).length ≤ 1 := by
      rw [hp]
      exact fun t ht => ok t (by simp [ht])
    exact (ih _ rest).trans hp

theorem duplicateWitness :
    ids (attach (fun _ => [some 3,some 3]) [(7,[])]) ≠ [7] := by decide

-- Names at all observed sites. Only newly bound names may change their
-- owner. Star expansion, NATURAL/USING and capture must be ruled out first.
abbrev Site := Nat
abbrev Owner := Nat
abbrev Resolution := Site → Option Owner
def patch (old : Resolution) (w : Site → Bool) (atSite : Site → Owner) : Resolution :=
  fun x => if w x then some (atSite x) else old x

theorem stable (old : Resolution) (w : Site → Bool) (f : Site → Owner)
    (fresh : ∀ s, w s = true → old s = none) (s : Site) (o : Owner)
    (used : old s = some o) : patch old w f s = some o := by
  have no : w s ≠ true := by intro h; have := fresh s h; simp [used] at this
  simp [patch,no,used]

theorem binds (old : Resolution) (w : Site → Bool) (f : Site → Owner)
    {s : Site} (h : w s = true) : patch old w f s = some (f s) := by simp [patch,h]

structure Receipt where
  rows : Nat
  joined : Nat
  hits : Nat
  populated : Nat
  conflicts : Nat
  canonical : Bool
def valid (r : Receipt) :=
  0 < r.populated && r.populated ≤ r.hits && r.hits ≤ r.rows &&
  r.joined == r.rows && r.conflicts == 0
def automatic (rs : List Receipt) (inOn : Bool) :=
  !rs.isEmpty && !inOn && rs.all (fun r => valid r && r.canonical && r.populated == r.rows)

theorem directTotal (rs : List Receipt) (j : Bool) (auto : automatic rs j)
    {r : Receipt} (h : r ∈ rs) :
    r.hits = r.rows ∧ r.joined = r.rows ∧ r.conflicts = 0 ∧ r.canonical ∧ j = false := by
  simp [automatic,List.all_eq_true] at auto
  have v := auto.2 r h
  simp [valid] at v
  grind

structure Step where
  budget : Nat
  current : Bool
  confirmed : Bool
  exact : Bool
  clean : Bool
  history : Bool
  executed : Bool
def accept (s : Step) (rs : List Receipt) (onSite selected : Bool) :=
  !rs.isEmpty && rs.all valid && (automatic rs onSite || selected) &&
  0 < s.budget && s.current && s.confirmed && s.exact && s.clean && s.history && s.executed

theorem choiceNeeded (s : Step) (rs : List Receipt) (j ans : Bool)
    (ok : accept s rs j ans) (notAuto : automatic rs j = false) : ans = true := by
  simp [accept,notAuto] at ok
  grind

theorem checks (s : Step) (rs : List Receipt) (j ans : Bool) (ok : accept s rs j ans) :
    0 < s.budget ∧ s.current ∧ s.confirmed ∧ s.exact ∧ s.clean ∧ s.history ∧ s.executed := by
  simp [accept] at ok
  grind

#print axioms lower
#print axioms measured
#print axioms project
#print axioms compose
#print axioms duplicateWitness
#print axioms stable
#print axioms binds
#print axioms directTotal
#print axioms choiceNeeded
#print axioms checks

-- Schedule an optional choice at the fourth slot of the five-trial loop.
-- Early options have priority. The original last-slot menus remain available.
def window (used limit : Nat) (terminal pending : Bool) : Bool :=
  used < limit && (terminal || (used == 3 && used + 1 < limit && !pending))

theorem reserve (u k : Nat) (p : Bool) (h : window u k false p) :
    u = 3 ∧ u + 1 < k ∧ p = false := by
  simp [window] at h
  grind

theorem charge (u k : Nat) (t p : Bool) (h : window u k t p) :
    u + 1 ≤ k := by
  simp [window] at h
  omega

#print axioms reserve
#print axioms charge

-- A newly supplied ON operand cannot itself justify a disconnected join.
-- The witness is a required column equality between the new role and a
-- role already in this join chain. Disjunctive equalities are not witnesses.
def links (right : Nat) (left : List Nat) (eq : Nat × Nat) : Bool :=
  (eq.1 == right && left.contains eq.2) || (eq.2 == right && left.contains eq.1)

theorem endpoints (right : Nat) (left : List Nat) (eqs : List (Nat × Nat))
    (fresh : right ∉ left) (h : eqs.any (links right left)) :
    ∃ e ∈ eqs, e.1 ≠ e.2 ∧ (e.1 = right ∨ e.2 = right) := by
  obtain ⟨e,he,h⟩ := List.any_eq_true.mp h
  refine ⟨e,he,?_⟩
  simp [links] at h
  grind

theorem noStaleCommit (s : Step) (rs : List Receipt) (j a : Bool)
    (gone : s.current = false) : accept s rs j a = false := by simp [accept,gone]

#print axioms endpoints
#print axioms noStaleCommit
end SourceExtension
