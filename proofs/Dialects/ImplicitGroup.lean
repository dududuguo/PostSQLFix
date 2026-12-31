/- Error 1140 for one base table without GROUP BY.

   All rows that satisfy WHERE form one group. A selected column is reported
   only if some legal table puts two values of that column in the group.

   Values are integers. A read atom stands for any predicate that depends only
   on its columns. External premises: name resolution, the split of WHERE into
   atoms, the declared keys, and that WHERE can be satisfied. Which predicates
   MySQL turns into constants is observed on the engine, not proved here. -/
set_option autoImplicit false
namespace ImplicitGroup

abbrev Row := Nat → Int

inductive Atom where
  | read (cols : List Nat) (test : Row → Bool)
  | low (col : Nat) (bound : Int)
  | high (col : Nat) (bound : Int)
  | ne (col : Nat) (value : Int)

/-- A read atom sees nothing but its listed columns. -/
def Atom.Local : Atom → Prop
  | .read cols test => ∀ r s : Row, (∀ c ∈ cols, r c = s c) → test r = test s
  | _ => True

def Atom.holds (r : Row) : Atom → Prop
  | .read _ test => test r = true
  | .low c v => v < r c
  | .high c v => r c < v
  | .ne c v => r c ≠ v

def Atom.reads (x : Nat) : Atom → Bool
  | .read cols _ => cols.contains x
  | _ => false

def Atom.lower (x : Nat) : Atom → Bool
  | .low c _ => c == x
  | _ => false

def Atom.upper (x : Nat) : Atom → Bool
  | .high c _ => c == x
  | _ => false

def Atom.size : Atom → Nat
  | .read _ _ => 0
  | .low _ v | .high _ v | .ne _ v => v.natAbs

/-- The value of the column may be forced by WHERE. -/
def fixed (w : List Atom) (x : Nat) : Bool :=
  w.any (·.reads x) || (w.any (·.lower x) && w.any (·.upper x))

/-- The decision. Every key needs a column that can change. -/
def varies (w : List Atom) (keys : List (List Nat)) (x : Nat) : Bool :=
  !fixed w x && keys.all (·.any (!fixed w ·))

def Where (w : List Atom) (r : Row) : Prop := ∀ a ∈ w, a.holds r

def total (w : List Atom) : Nat := (w.map Atom.size).sum

/-- Move every column that is not fixed past all bounds. -/
def shift (w : List Atom) (r : Row) : Row := fun x =>
  let far : Int := (total w + (r x).natAbs + 1 : Nat)
  if fixed w x then r x else if w.any (·.upper x) then -far else far

theorem size_le {w : List Atom} {a : Atom} (h : a ∈ w) : a.size ≤ total w := by
  induction w with
  | nil => cases h
  | cons b w ih =>
    simp only [total, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      simp only [total] at this
      omega

theorem shift_fixed {w : List Atom} {x : Nat} (r : Row) (h : fixed w x = true) :
    shift w r x = r x := by
  simp [shift, h]

theorem shift_moves {w : List Atom} {x : Nat} (r : Row) (h : fixed w x = false) :
    shift w r x ≠ r x := by
  simp only [shift, h]
  split <;> simp_all <;> split <;> omega

theorem shift_holds {w : List Atom} {r : Row} (loc : ∀ a ∈ w, a.Local) (h : Where w r) :
    Where w (shift w r) := by
  intro a ha
  have hr := h a ha
  have hs := size_le ha
  cases a with
  | read cols test =>
    have same : test (shift w r) = test r := by
      apply loc _ ha
      intro c hc
      apply shift_fixed
      simp only [fixed, Bool.or_eq_true]
      exact Or.inl (List.any_eq_true.mpr ⟨_, ha, by simpa [Atom.reads] using hc⟩)
    simpa [Atom.holds, same] using hr
  | low c v =>
    simp only [Atom.holds, Atom.size] at *
    have lo : w.any (·.lower c) = true := List.any_eq_true.mpr ⟨_, ha, by simp [Atom.lower]⟩
    cases hf : fixed w c with
    | true => rw [shift_fixed r hf]; exact hr
    | false =>
      have up : w.any (·.upper c) = false := by
        cases hu : w.any (·.upper c) with
        | false => rfl
        | true => simp [fixed, lo, hu] at hf
      simp only [shift, hf, up]
      simp
      omega
  | high c v =>
    simp only [Atom.holds, Atom.size] at *
    have up : w.any (·.upper c) = true := List.any_eq_true.mpr ⟨_, ha, by simp [Atom.upper]⟩
    cases hf : fixed w c with
    | true => rw [shift_fixed r hf]; exact hr
    | false =>
      simp only [shift, hf, up]
      simp
      omega
  | ne c v =>
    simp only [Atom.holds, Atom.size] at *
    cases hf : fixed w c with
    | true => rw [shift_fixed r hf]; exact hr
    | false =>
      simp only [shift, hf]
      split
      · simp_all
      · split <;> omega

/-- Two rows may share a table if they differ somewhere on every key. -/
def Legal (keys : List (List Nat)) (r s : Row) : Prop := ∀ k ∈ keys, ∃ c ∈ k, r c ≠ s c

/-- A reported column takes two values inside the single group of a legal table. -/
theorem varies_sound {w : List Atom} {keys : List (List Nat)} {x : Nat} {r : Row}
    (loc : ∀ a ∈ w, a.Local) (sat : Where w r) (h : varies w keys x = true) :
    ∃ s, Where w s ∧ Legal keys r s ∧ r x ≠ s x := by
  simp only [varies, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true] at h
  refine ⟨shift w r, shift_holds loc sat, ?_, Ne.symm (shift_moves r h.1)⟩
  intro k hk
  obtain ⟨c, hc, hf⟩ := h.2 k hk
  exact ⟨c, hc, Ne.symm (shift_moves r hf)⟩

/-- Reads and keys only ever remove reports. -/
theorem varies_mono {w v : List Atom} {keys more : List (List Nat)} {x : Nat}
    (hw : ∀ a ∈ w, a ∈ v) (hk : ∀ k ∈ keys, k ∈ more) (h : varies v more x = true) :
    varies w keys x = true := by
  have lift : ∀ (p : Atom → Bool), v.any p = false → w.any p = false := by
    intro p hp
    rw [List.any_eq_false] at *
    exact fun a ha => hp a (hw a ha)
  have weak : ∀ y, fixed v y = false → fixed w y = false := by
    intro y hy
    simp only [fixed, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at *
    exact ⟨lift _ hy.1, hy.2.imp (lift _) (lift _)⟩
  simp only [varies, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true] at *
  refine ⟨weak x h.1, fun k hk' => ?_⟩
  obtain ⟨c, hc, hf⟩ := h.2 k (hk k hk')
  exact ⟨c, hc, weak c hf⟩

/-- Why the key test is needed: a = 1 on key a leaves one row, so b is constant. -/
theorem pinned_key (r s : Row) (hr : Where [.read [0] (fun t => t 0 == 1)] r)
    (hs : Where [.read [0] (fun t => t 0 == 1)] s) : ¬ Legal [[0]] r s := by
  intro h
  obtain ⟨c, hc, hne⟩ := h [0] (by simp)
  have a := hr _ (List.mem_singleton.mpr rfl)
  have b := hs _ (List.mem_singleton.mpr rfl)
  simp [Atom.holds] at a b hc
  subst hc
  exact hne (a.trans b.symm)

/-- Why two bounds are not enough: 0 < b and b < 2 leave b = 1. -/
theorem two_bounds (r s : Row) (hr : Where [.low 0 0, .high 0 2] r)
    (hs : Where [.low 0 0, .high 0 2] s) : r 0 = s 0 := by
  have a := hr (.low 0 0) (by simp)
  have b := hr (.high 0 2) (by simp)
  have c := hs (.low 0 0) (by simp)
  have d := hs (.high 0 2) (by simp)
  simp only [Atom.holds] at a b c d
  omega

#guard varies [] [[0]] 1
#guard varies [.low 1 1] [[0]] 1
#guard varies [.ne 1 1, .high 1 5] [[0]] 1
#guard !varies [.low 1 1, .high 1 5] [[0]] 1
#guard !varies [.read [1, 2] fun _ => true] [[0]] 1
#guard varies [.read [1, 2] fun _ => true] [[0]] 0
#guard !varies [.read [0] fun _ => true] [[0]] 1
#guard varies [.read [0] fun _ => true] [[0, 2]] 1
#guard !varies [.read [0] fun _ => true, .low 2 1, .high 2 4] [[0, 2]] 1

/-- Three columns. Each line has a key set, atom codes and one bit per column. -/
def pool : List (String × Atom) :=
  let yes : Row → Bool := fun _ => true
  [("r0", .read [0] yes), ("r1", .read [1] yes), ("r2", .read [2] yes),
   ("r01", .read [0, 1] yes), ("r02", .read [0, 2] yes), ("r12", .read [1, 2] yes)] ++
  (List.range 3).flatMap fun c =>
    [(s!"l{c}", .low c 1), (s!"h{c}", .high c 9), (s!"n{c}", .ne c 5)]

def choose : Nat → List (String × Atom) → List (List (String × Atom))
  | 0, _ => [[]]
  | _, [] => [[]]
  | n+1, a :: rest => choose (n+1) rest ++ (choose n rest).map (a :: ·)

def keySets : List (String × List (List Nat)) :=
  [("-", []), ("0", [[0]]), ("01", [[0, 1]]), ("0 12", [[0], [1, 2]])]

def table : List String :=
  keySets.flatMap fun (label, keys) => (choose 3 pool).map fun w =>
    let bits := (List.range 3).map fun x => if varies (w.map (·.2)) keys x then "1" else "0"
    s!"{label}\t{" ".intercalate (w.map (·.1))}\t{"".intercalate bits}"

end ImplicitGroup
