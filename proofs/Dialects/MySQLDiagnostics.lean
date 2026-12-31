import MySQLReceipt
set_option autoImplicit false
namespace MySQLDiagnostics
open MySQL

/-- A successful MySQL projection has an item, even when a permissive front
    end constructs a Select node with an empty expression list. -/
theorem projection_nonempty (m : SqlMode) (src : Txt) (n : Nat)
    (s t : List Tok × Nat) (xs : List SelItem)
    (h : (pSelItems m src n).run s = .ok (xs, t)) : xs ≠ [] := by
  cases n with
  | zero =>
    rw [pSelItems] at h
    obtain ⟨tokens, pos⟩ := s
    cases tokens <;> contradiction
  | succ n =>
    rw [pSelItems, StateT.run_bind] at h
    cases r : (pSelItem m src n).run s with
    | error e => rw [r] at h; contradiction
    | ok pair =>
      obtain ⟨i, u⟩ := pair
      rw [r] at h
      change ((sym? [44]) >>= fun b => if b = true then
        (pSelItems m src n >>= fun rest => pure (i :: rest)) else pure [i]).run u =
        .ok (xs, t) at h
      rw [StateT.run_bind] at h
      cases c : (sym? [44]).run u with
      | error => rw [c] at h; contradiction
      | ok pair =>
        obtain ⟨b, v⟩ := pair
        rw [c] at h
        cases b with
        | false =>
          change Except.ok (ε := PErr) ([i], v) = .ok (xs, t) at h
          cases h
          simp
        | true =>
          change (pSelItems m src n >>= fun rest => pure (i :: rest)).run v =
            .ok (xs, t) at h
          rw [StateT.run_bind] at h
          cases tail : (pSelItems m src n).run v with
          | error => rw [tail] at h; contradiction
          | ok pair =>
            obtain ⟨ys, w⟩ := pair
            rw [tail] at h
            change Except.ok (ε := PErr) (i :: ys, w) = .ok (xs, t) at h
            cases h
            simp

/-- Only unqualified bare calls from a nonnative allowlist are considered.
    Missing catalog evidence must never mean that a routine does not exist. -/
def missing (bare foreignName : Bool) (catalog : Option (List String)) (name : String) :=
  bare && foreignName && catalog.any (fun names => !names.contains name)

theorem missing_iff (b f : Bool) (catalog : Option (List String)) (name : String) :
    missing b f catalog name = true ↔
      b = true ∧ f = true ∧ ∃ names, catalog = some names ∧ name ∉ names := by
  cases catalog <;> simp [missing, and_assoc]

theorem missing_sound (native installed : String → Prop)
    (b f : Bool) (catalog : Option (List String)) (name : String)
    (verified : f = true → ¬ native name)
    (complete : ∀ names, catalog = some names → installed name → name ∈ names)
    (h : missing b f catalog name = true) : ¬ (native name ∨ installed name) := by
  obtain ⟨_, hf, names, hc, absent⟩ := (missing_iff b f catalog name).mp h
  exact fun h => h.elim (verified hf) (fun hi => absent (complete names hc hi))

/-- ER_NO_TABLES_USED applies to a projected star with no real row source.
    The select list of an EXISTS operand does not expose a row. -/
def starWithoutSource (bareStar existsOperand : Bool) (sources : List String) :=
  bareStar && !existsOperand && sources.isEmpty

theorem star_iff (star ex : Bool) (tables : List String) :
    starWithoutSource star ex tables = true ↔
      star = true ∧ ex = false ∧ tables = [] := by
  simp [starWithoutSource, and_assoc]

#guard starWithoutSource true false []
#guard !starWithoutSource true true []
#guard !starWithoutSource false false []
#print axioms star_iff
#guard !MySQLReceipt.parses "SELECT "
#guard !MySQLReceipt.parses "SELECT FROM t"
#guard !MySQLReceipt.parses "SELECT 1 UNION SELECT"
#guard MySQLReceipt.parses "SELECT 1 FROM DUAL"
#guard !missing true true none "STRFTIME"
#guard !missing true true (some ["STRFTIME"]) "STRFTIME"
#guard missing true true (some []) "STRFTIME"
#print axioms projection_nonempty
#print axioms missing_sound
end MySQLDiagnostics
