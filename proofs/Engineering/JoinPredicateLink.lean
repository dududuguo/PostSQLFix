/-!
JOIN predicates other than an equality of two bare columns, checked in
repair/binding_contract.py (`_link_error`).

The frozen `Bridge.link` covers `x.a = y.b` only. This model covers one atomic
predicate of an ON condition with any operator and any operand expressions. It
sees the predicate as the list of its qualified column references, before and
after a binding edit of fixed shape.

External premises, not proved here: SQL parsing, the split of ON at AND, OR and
NOT, the visible roles, and that the edit changed column references only.
-/
set_option autoImplicit false
namespace JoinPredicateLink

abbrev Role := Nat

structure Ref where
  role : Role
  col : Nat
  deriving Repr, DecidableEq

/-- One reference position, before and after the edit. -/
abbrev Site := Ref × Ref

def before (p : List Site) : List Role := p.map fun s => s.1.role
def after (p : List Site) : List Role := p.map fun s => s.2.role

def unchanged (p : List Site) : Bool := p.all fun s => s.1 == s.2

/-- At least two distinct roles. -/
def crosses (rs : List Role) : Bool := rs.any fun a => rs.any fun b => a != b

/-- The predicate relates the role introduced by this JOIN to another role. -/
def Linked (i : Role) (rs : List Role) : Prop := i ∈ rs ∧ ∃ r ∈ rs, r ≠ i

/-- A role that was visible stays where it was. -/
def pinned (vis : List Role) (p : List Site) : Bool :=
  p.all fun s => !vis.contains s.1.role || s.1.role == s.2.role

/-- The introduced role must appear, unless the original predicate was a fully
visible condition on other roles. -/
def keeps (vis : List Role) (i : Role) (p : List Site) : Bool :=
  (after p).contains i || (!(before p).contains i && (before p).all vis.contains)

def accept (vis : List Role) (i : Role) (p : List Site) : Bool :=
  unchanged p || !crosses (before p) ||
    ((after p).all vis.contains && pinned vis p && crosses (after p) && keeps vis i p)

/-- The rule already in force for `x.a = y.b`, as in `Bridge.link`. -/
def edge (vis : List Role) (i : Role) (a b : Site) : Bool :=
  unchanged [a, b] ||
    (vis.contains a.2.role && vis.contains b.2.role && pinned vis [a, b] &&
      a.2.role != b.2.role && (a.2.role == i || b.2.role == i))

theorem crosses_other (i : Role) (rs : List Role) (h : crosses rs = true) :
    ∃ r ∈ rs, r ≠ i := by
  simp only [crosses, List.any_eq_true, bne_iff_ne] at h
  obtain ⟨a, ha, b, hb, hab⟩ := h
  by_cases hi : a = i
  · exact ⟨b, hb, fun hbi => hab (hi.trans hbi.symm)⟩
  · exact ⟨a, ha, hi⟩

theorem linked_crosses (i : Role) (rs : List Role) (h : Linked i rs) :
    crosses rs = true := by
  obtain ⟨hi, r, hr, hne⟩ := h
  simp only [crosses, List.any_eq_true, bne_iff_ne]
  exact ⟨r, hr, i, hi, hne⟩

theorem unchanged_roles (p : List Site) (h : unchanged p = true) : after p = before p := by
  simp only [unchanged, List.all_eq_true, beq_iff_eq] at h
  simp only [after, before]
  exact List.map_congr_left fun s hs => by rw [h s hs]

/-- An accepted edit never disconnects the role that the JOIN introduces. -/
theorem link_preserved (vis : List Role) (i : Role) (p : List Site)
    (h : accept vis i p = true) (hl : Linked i (before p)) : Linked i (after p) := by
  simp only [accept, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | h
  · rw [unchanged_roles p h]; exact hl
  · simp [linked_crosses i _ hl] at h
  · obtain ⟨⟨_, hc⟩, hk⟩ := h
    have hi : i ∈ after p := by simpa [keeps, hl.1] using hk
    exact ⟨hi, crosses_other i _ hc⟩

/-- A role visible in a condition that crosses roles is not redirected. -/
theorem visible_role_kept (vis : List Role) (i : Role) (p : List Site)
    (h : accept vis i p = true) (hc : crosses (before p) = true) :
    ∀ s ∈ p, s.1.role ∈ vis → s.2.role = s.1.role := by
  intro s hs hv
  simp only [accept, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | h
  · simp only [unchanged, List.all_eq_true, beq_iff_eq] at h
    rw [h s hs]
  · simp [hc] at h
  · have hp := h.1.1.2
    simp only [pinned, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp s hs with hn | he
    · simp [hv] at hn
    · exact he.symm

/-- A filter on one role carries no obligation, whatever its repair. -/
theorem filter_unaffected (vis : List Role) (i : Role) (p : List Site)
    (h : crosses (before p) = false) : accept vis i p = true := by
  simp [accept, h]

/-- On two references the rule never rejects what the equality rule accepts. -/
theorem no_stricter_than_edge (vis : List Role) (i : Role) (a b : Site)
    (h : edge vis i a b = true) : accept vis i [a, b] = true := by
  simp only [edge, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with h | ⟨⟨⟨⟨ha, hb⟩, hp⟩, hne⟩, hi⟩
  · simp [accept, h]
  · have hc : crosses (after [a, b]) = true := by
      simp only [crosses, after, List.any_eq_true, bne_iff_ne]
      exact ⟨a.2.role, by simp, b.2.role, by simp, hne⟩
    have hk : keeps vis i [a, b] = true := by
      rcases hi with hi | hi <;> simp [keeps, after, hi]
    have hv : (after [a, b]).all vis.contains = true := by
      simp only [after, List.map_cons, List.map_nil, List.all_cons, List.all_nil, ha, hb,
        Bool.and_self]
    simp [accept, hv, hp, hc, hk]

/-- Why the link matters. A predicate that reads only the roles `rs` has the
same truth value for every row of a role outside `rs`, so that JOIN admits
either all of its rows or none. -/
theorem unlinked_is_constant {Row : Type} (rs : List Role) (i : Role)
    (P : (Role → Row) → Bool)
    (reads : ∀ e f : Role → Row, (∀ r ∈ rs, e r = f r) → P e = P f)
    (hi : i ∉ rs) (e : Role → Row) (row : Row) :
    P (fun r => if r = i then row else e r) = P e := by
  apply reads
  intro r hr
  have : r ≠ i := fun h => hi (h ▸ hr)
  simp [this]

/-- `t.a <=> u.zz` rewritten to `t.a <=> t.b` had no applicable check. -/
theorem unchecked_counterexample :
    let p : List Site := [(⟨0, 0⟩, ⟨0, 0⟩), (⟨1, 0⟩, ⟨0, 1⟩)]
    Linked 1 (before p) ∧ ¬ Linked 1 (after p) ∧ accept [0, 1] 1 p = false := by
  refine ⟨⟨by decide, 0, by decide, by decide⟩, ?_, by decide⟩
  rintro ⟨h, _⟩
  revert h
  decide

#guard accept [0, 1] 1 [(⟨0, 0⟩, ⟨0, 0⟩), (⟨1, 0⟩, ⟨1, 1⟩)]
#guard !accept [0, 1, 2] 2 [(⟨1, 0⟩, ⟨1, 0⟩), (⟨2, 0⟩, ⟨0, 1⟩)]
-- A condition on two earlier roles does not have to mention the new one.
#guard accept [0, 1, 2] 2 [(⟨0, 0⟩, ⟨0, 0⟩), (⟨1, 0⟩, ⟨1, 1⟩)]
#guard !accept [0, 1] 1 [(⟨0, 0⟩, ⟨0, 0⟩), (⟨9, 0⟩, ⟨0, 1⟩)]

/-! Decisions for the Python comparison. Role 9 is declared nowhere. -/

def roles : List Role := [0, 1, 2, 9]

def moves (r : Role) : List Site :=
  (⟨r, 0⟩, ⟨r, 0⟩) :: roles.map fun s => (⟨r, 0⟩, ⟨s, 1⟩)

def flag (b : Bool) : String := if b then "1" else "0"

def table : List String :=
  [([0, 1], 1), ([0, 1, 2], 2)].flatMap fun (vis, i) =>
    roles.flatMap fun a => roles.flatMap fun b =>
      (moves a).flatMap fun x => (moves b).map fun y =>
        "\t".intercalate ([i, a, x.2.role, x.2.col, b, y.2.role, y.2.col].map toString ++
          [flag (accept vis i [x, y]), flag (edge vis i x y)])

#guard table.length == 800

end JoinPredicateLink
