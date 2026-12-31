/- Post-execution veto for a successful GROUP_CONCAT observation and
   pre-execution diagnostics for an implicit group. External premises:
   warnings belong to the drained statement, column identities are resolved,
   and "complete" denotes a supported MySQL dependency analysis. -/
namespace MySQLReceipts

def pass (candidate concat : Bool) (count : Nat) (codes : List Nat) : Bool :=
  !candidate || !concat || (count == codes.length && !codes.contains 1260)

theorem original (concat : Bool) (n : Nat) (cs : List Nat) :
    pass false concat n cs = true := by simp [pass]

theorem exact_receipt (n : Nat) (cs : List Nat) :
    pass true true n cs = true ↔ n = cs.length ∧ 1260 ∉ cs := by
  simp [pass]

theorem cut (n : Nat) (cs : List Nat) (h : 1260 ∈ cs) :
    pass true true n cs = false := by simp [pass, h]

theorem missing (n : Nat) (cs : List Nat) (h : n ≠ cs.length) :
    pass true true n cs = false := by simp [pass, h]

/-- Inputs include direct reads or the expanded projection star, never COUNT(*). -/
def report (implicitGroup complete : Bool) (known inputs : List Nat) : Bool :=
  implicitGroup && complete && inputs.any (fun c => !known.contains c)

theorem diagnostic (g c : Bool) (k xs : List Nat) :
    report g c k xs = true ↔ (g = true ∧ c = true) ∧ ∃ x ∈ xs, x ∉ k := by
  simp [report, List.any_eq_true]

theorem fixed (g c : Bool) (k xs : List Nat) (h : ∀ x ∈ xs, x ∈ k) :
    report g c k xs = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_, x, hx, bad⟩ := (diagnostic g c k xs).mp yes
  exact bad (h x hx)

theorem incomplete (g : Bool) (k xs : List Nat) :
    report g false k xs = false := by simp [report]

/-- Overestimate which base columns may be fixed by WHERE and JOIN.
    The extraction premise must cover every predicate read and every key. -/
def possible (reads : List Nat) (keys : List (List Nat)) (x : Nat) : Prop :=
  x ∈ reads ∨ ∃ key ∈ keys, ∀ k ∈ key, k ∈ reads

theorem upper_bound {fixed reads : List Nat} {keys : List (List Nat)} {x : Nat}
    (covers : ∀ c ∈ fixed, c ∈ reads) (h : possible fixed keys x) :
    possible reads keys x := by
  rcases h with hx | ⟨key, hk, hkey⟩
  · exact Or.inl (covers x hx)
  · exact Or.inr ⟨key, hk, fun k hmem => covers k (hkey k hmem)⟩

theorem outside_bound {fixed reads : List Nat} {keys : List (List Nat)} {x : Nat}
    (covers : ∀ c ∈ fixed, c ∈ reads) (unread : x ∉ reads)
    (incomplete : ∀ key ∈ keys, ∃ k ∈ key, k ∉ reads) :
    ¬ possible fixed keys x := by
  intro h
  rcases upper_bound covers h with hx | ⟨key, hk, hkey⟩
  · exact unread hx
  · obtain ⟨k, hmem, absent⟩ := incomplete key hk
    exact absent (hkey k hmem)

#print axioms upper_bound
#print axioms outside_bound
#guard !(pass true true 1 [1260])
#guard pass true true 1 [1292]
#guard !(pass true true 3 [1292])
#guard report true true [1] [1,2]
#guard !(report true true [1,2] [1,2])
#print axioms original
#print axioms exact_receipt
#print axioms cut
#print axioms missing
#print axioms diagnostic
#print axioms fixed
#print axioms incomplete
end MySQLReceipts
