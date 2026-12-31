import FKPrompt

/- Second, context-preserving presentation policy. The original normalized
   catalog and the descriptor of each intact row are inputs, not outputs of
   the compressor. Width is measured on the actual serialized catalog; there
   is no tokenizer or model-performance assumption. -/
set_option autoImplicit false
namespace FKContext
open FKPrompt

abbrev Columns := String → List String
abbrev Width := Catalog → Nat

structure Turn where
  original : Bool
  retries : Nat
  feedback : Bool
  deriving DecidableEq, Repr

def first : Turn := ⟨true, 0, false⟩

/-- The independent inventory includes even disconnected column providers
    and FK endpoints outside every displayed route. -/
def necessary (c : Catalog) (q : Request) (cols : Columns) (n : String) : Prop :=
  n ∈ q.words ∨ (∃ f ∈ cols n, f ∈ q.words) ∨
  ∃ e ∈ c.keys, e.1.1 = n ∨ e.2.1 = n

def extend (c : Catalog) (q : Request) (cols : Columns) : Request :=
  let suppliers := (c.tables.map Prod.fst).filter fun n =>
    (cols n).any (fun f => q.words.contains f)
  let left := c.keys.map (fun e => e.1.1)
  let right := c.keys.map (fun e => e.2.1)
  {q with words := q.words ++ suppliers ++ left ++ right}

def candidate (c : Catalog) (q : Request) (cols : Columns) : Catalog :=
  if q.sources.all (fun n => q.words.contains n)
  then view c (extend c q cols)
  else c

def permit (s : Turn) (full small origKeys keptKeys : Nat) : Bool :=
  s.original && (s.retries == 0) && !s.feedback && (origKeys == keptKeys) &&
  decide (0 < small) && decide (small < full) && decide (4 * full ≤ 5 * small)

def display (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width) : Catalog :=
  let d := candidate c q cols
  if permit s (w c) (w d) c.keys.length d.keys.length then d else c

theorem inventory (c : Catalog) (q : Request) (cols : Columns) (n : String)
    (hn : n ∈ c.tables.map Prod.fst) :
    n ∈ (extend c q cols).words ↔ necessary c q cols n := by
  simp only [extend, List.mem_append, List.mem_filter, hn, true_and,
    List.any_eq_true, List.contains_iff_mem, necessary]
  constructor
  · rintro (((a|a)|a)|a)
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · obtain ⟨e,he,h⟩ := List.mem_map.mp a
      exact Or.inr (Or.inr ⟨e,he,Or.inl h⟩)
    · obtain ⟨e,he,h⟩ := List.mem_map.mp a
      exact Or.inr (Or.inr ⟨e,he,Or.inr h⟩)
  · rintro (a|a|⟨e,he,h|h⟩)
    · exact Or.inl (Or.inl (Or.inl a))
    · exact Or.inl (Or.inl (Or.inr a))
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨e,he,h⟩))
    · exact Or.inr (List.mem_map.mpr ⟨e,he,h⟩)

theorem permit_iff (s : Turn) (a b m n : Nat) :
    permit s a b m n = true ↔
      s = first ∧ m = n ∧ 0 < b ∧ b < a ∧ 4*a ≤ 5*b := by
  rcases s with ⟨i,k,r⟩
  simp [permit, first, and_assoc]

theorem changed (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width)
    (h : display c q cols s w ≠ c) :
    s = first ∧ c.keys.length = (display c q cols s w).keys.length ∧
    0 < w (display c q cols s w) ∧ w (display c q cols s w) < w c ∧
    4*w c ≤ 5*w (display c q cols s w) := by
  unfold display at *
  dsimp only at *
  split at h <;> rename_i e
  · rw [if_pos e]
    exact (permit_iff ..).mp e
  · exact False.elim (h rfl)

theorem retriesFull (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width)
    (h : s ≠ first) : display c q cols s w = c := by
  exact Classical.byContradiction fun m => h (changed c q cols s w m).1

theorem widthFloor (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width) :
    4*w c ≤ 5*w (display c q cols s w) ∧ w (display c q cols s w) ≤ w c := by
  by_cases h : display c q cols s w = c
  · rw [h]
    omega
  · obtain ⟨_,_,_,lt,lo⟩ := changed c q cols s w h
    exact ⟨lo,Nat.le_of_lt lt⟩

theorem noInventedData (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width) :
    (display c q cols s w).tables.Sublist c.tables ∧
    (display c q cols s w).keys.Sublist c.keys := by
  unfold display
  dsimp only
  split
  · unfold candidate
    split
    · exact subsequences _ _
    · exact ⟨.refl _, .refl _⟩
  · exact ⟨.refl _, .refl _⟩

theorem allKeys (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width) :
    (display c q cols s w).keys = c.keys := by
  by_cases h : display c q cols s w = c
  · rw [h]
  · exact (noInventedData c q cols s w).2.eq_of_length_le
      (Nat.le_of_eq (changed c q cols s w h).2.1)

theorem allRoutes (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width)
    (r : List Edge) :
    supports (display c q cols s w) r ↔ supports c r := by
  unfold supports
  rw [allKeys]

theorem completeBlock (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width)
    (n : String) (owner : n ∈ c.tables.map Prod.fst) (need : necessary c q cols n) :
    (display c q cols s w).tables.filter (fun t => t.1 == n) =
      c.tables.filter (fun t => t.1 == n) := by
  unfold display
  dsimp only
  split
  · unfold candidate
    split
    · exact fullMetadata _ _ _ ((inventory c q cols n owner).mpr need)
    · rfl
  · rfl

theorem allSuppliers (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width)
    (t : Table) (row : t ∈ c.tables) (f : String) (provider : f ∈ cols t.1)
    (mentioned : f ∈ q.words) : t ∈ (display c q cols s w).tables := by
  have m := completeBlock c q cols s w t.1 (List.mem_map.mpr ⟨t,row,rfl⟩)
    (Or.inr (Or.inl ⟨f,provider,mentioned⟩))
  have frow : t ∈ c.tables.filter (fun x => x.1 == t.1) := List.mem_filter.mpr ⟨row, by simp⟩
  rw [←m] at frow
  exact (List.mem_filter.mp frow).1

theorem missingFull (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width)
    (n : String) (source : n ∈ q.sources) (missing : n ∉ q.words) :
    display c q cols s w = c := by
  have no : ¬q.sources.all (fun t => q.words.contains t) = true := by
    intro p
    exact missing (List.contains_iff_mem.mp (List.all_eq_true.mp p n source))
  simp only [display, candidate, if_neg no, ite_self]

theorem removedOnlyIsolated (c : Catalog) (q : Request) (cols : Columns) (s : Turn) (w : Width)
    (t : Table) (row : t ∈ c.tables) (removed : t ∉ (display c q cols s w).tables) :
    s = first ∧ t.1 ∉ q.words ∧ (∀ f ∈ cols t.1, f ∉ q.words) ∧
      ∀ e ∈ c.keys, e.1.1 ≠ t.1 ∧ e.2.1 ≠ t.1 := by
  have diff : display c q cols s w ≠ c := fun h => removed (h.symm ▸ row)
  have no : ¬necessary c q cols t.1 := by
    intro h
    have m := completeBlock c q cols s w t.1 (List.mem_map.mpr ⟨t,row,rfl⟩) h
    have ht : t ∈ c.tables.filter (fun x => x.1 == t.1) := List.mem_filter.mpr ⟨row, by simp⟩
    rw [←m] at ht
    exact removed (List.mem_filter.mp ht).1
  refine ⟨(changed c q cols s w diff).1,fun h => no (Or.inl h),?_,?_⟩
  · exact fun f hf h => no (Or.inr (Or.inl ⟨f,hf,h⟩))
  · exact fun e he => ⟨fun h => no (Or.inr (Or.inr ⟨e,he,Or.inl h⟩)),
                        fun h => no (Or.inr (Or.inr ⟨e,he,Or.inr h⟩))⟩

def sampleCols (providers : Nat) (n : String) : List String :=
  if n ∈ sample providers then ["needle"] else []

def examples (m w s p : Nat) : Catalog :=
  display (catalog m) ⟨true,"needle" :: sample w,sample s⟩ (sampleCols p)
    first (fun c => 70 + 10*c.tables.length)

#guard (examples 1 1 1 0).tables.map Prod.fst == ["a","b"]
#guard (examples 1 1 1 4).tables.map Prod.fst == ["a","b","c"]
#guard (examples 1 1 2 0).tables.map Prod.fst == ["a","b","c"]
#guard permit first 100 80 3 3
#guard !(permit first 100 79 3 3)
#guard !(permit ⟨true,1,false⟩ 100 90 3 3)
#guard !(permit ⟨true,0,true⟩ 100 90 3 3)
#guard !(permit ⟨false,0,false⟩ 100 90 3 3)
#guard !(permit first 100 90 3 2)

def emit : IO Unit := do
  for m in [:16] do
    for w in [:8] do
      for s in [:8] do
        for p in [:8] do
          let c := examples m w s p
          let names := String.join (c.tables.map Prod.fst)
          let links := String.join (c.keys.map fun e => e.1.1 ++ e.2.1)
          IO.println s!"context {m} {w} {s} {p} {names} {links}"
  for orig in [false,true] do
    for feedback in [false,true] do
      for r in [:3] do
        for n in [0,79,80,81,99,100,101] do
          for k in [:3] do
            let yes := permit ⟨orig,r,feedback⟩ 100 n 1 k
            IO.println s!"permit {orig} {feedback} {r} {n} {k} {yes}"
end FKContext
