import Proofs.ScopeCTE.Exports
import Proofs.Contracts.Lookup

/-!
Two local repair contracts. They do not assume the input query was executable.
Identifiers and values use the caller's normalized SQL equality. The producer
theorem applies to direct column exports; the partition theorem assumes one
fixed multiset of rows after FROM/JOIN/WHERE, without a window frame.
-/
set_option autoImplicit false
namespace TerminalScopes
open PostSQLFix.ScopeCTE.Exports

def renameInput (label target : String) (l : Layer) : Layer :=
  l.map fun p => (p.1, if p.1 = label then target else p.2)

theorem unchangedLabels (label target : String) (l : Layer) :
    (renameInput label target l).map Prod.fst = l.map Prod.fst := by
  simp [renameInput, Function.comp_def]

theorem lookup (l : Layer) (label target use : String) :
    unique (renameInput label target l) use =
      (unique l use).map (fun old => if use = label then target else old) := by
  unfold unique renameInput
  rw [List.filter_map]
  simp only [Function.comp_def]
  generalize h : List.filter (fun p : String × String => p.1 == use) l = found
  match found with
  | [] => rfl
  | [p] =>
    have hp : p.1 = use := by
      have he : p ∈ l.filter (fun v => v.1 == use) := by rw [h]; simp
      exact beq_iff_eq.mp (List.mem_filter.mp he).2
    simp [hp]
  | _ :: _ :: _ => rfl

/-- The caller provides a real, unique new field, and names of all
    other direct exports are already resolved. The invalid input may have
    no valid projection. No repair ever relies on a duplicate output name. -/
theorem validAfter {l : Layer} {s : Schema} {label target : String}
    (present : label ∈ l.map Prod.fst) (names : (l.map Prod.fst).Nodup)
    (targetOk : ∃ f, unique s target = some f)
    (other : ∀ p ∈ l, p.1 ≠ label → ∃ f, unique s p.2 = some f) :
    (project s (renameInput label target l)).isSome = true := by
  apply (Proofs.exactDomain _ _).mpr
  refine ⟨?_, by rwa [unchangedLabels], ?_⟩
  · intro h
    have e := unchangedLabels label target l
    rw [h] at e
    rw [← e] at present
    contradiction
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    dsimp
    split
    · exact targetOk
    · exact other x hx (by assumption)

/-- Any suffix of projection-only consumers keeps using the old label.
    Its provenance changes precisely at the edited input. -/
theorem lineage {l : Layer} {s t : Schema} {label target : String} {ls : List Layer}
    (ok : run s (renameInput label target l :: ls) = some t)
    {use read old : String} (path : trace use ls = some read) (src : unique l read = some old) :
    unique t use = unique s (if read = label then target else old) := by
  rw [Proofs.lineage _ _ _ ok, trace, path]
  simp [lookup,src]

namespace Partition
open PostSQLFix.Contracts.Lookup
variable {R K V : Type} [DecidableEq K] [DecidableEq V]

def countDistinct (value : R → Option V) (rows : List R) :=
  ((rows.filterMap value).eraseDups).length

def byKey (key : R → Option K) (value : R → Option V) (rows : List R) (k : Option K) :=
  countDistinct value (rows.filter fun r => decide (key r = k))

def groups (key : R → Option K) (value : R → Option V) (rows : List R) :=
  ((rows.map key).dedup).map fun k => (k, byKey key value rows k)

-- Compare partition keys with <=>. A NULL key is present as some none.
def matchesFor (key : R → Option K) (value : R → Option V) (rows : List R) (r : R) :=
  matching (fun g => some g.1) (groups key value rows) (some (key r))

theorem uniqueMatch (key : R → Option K) (value : R → Option V) (rows : List R)
    (r : R) (hr : r ∈ rows) :
    matchesFor key value rows r = [(key r, byKey key value rows (key r))] := by
  unfold matchesFor matching groups
  rw [List.filter_map]
  have nodup := List.nodup_dedup (rows.map key)
  have mem : key r ∈ (rows.map key).dedup := by simp [List.mem_map]; exact ⟨r,hr,rfl⟩
  generalize (rows.map key).dedup = xs at mem nodup ⊢
  have hk : xs.filter (fun k => hit (some (key r)) (some k)) = [key r] := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      obtain ⟨notin,nd⟩ := List.nodup_cons.mp nodup
      by_cases h : key r = x
      · subst x
        rw [List.filter_cons_of_pos (by simp [hit])]
        have : xs.filter (fun k => hit (some (key r)) (some k)) = [] := by
          simp [List.filter_eq_nil_iff, hit]
          grind
        rw [this]
      · rw [List.filter_cons_of_neg (by simp [hit,h])]
        exact ih ((List.mem_cons.mp mem).resolve_left h) nd
  simpa [Function.comp_def] using congrArg
    (fun xs => xs.map fun k => (k, byKey key value rows k)) hk

theorem exactJoin (key : R → Option K) (value : R → Option V) (rows : List R) :
    leftJoin (fun r => some (key r)) (fun g => some g.1) rows (groups key value rows) =
      rows.map (fun r => (r, some (key r, byKey key value rows (key r)))) := by
  suffices ∀ xs : List R, (∀ x ∈ xs, x ∈ rows) →
      leftJoin (fun r => some (key r)) (fun g => some g.1) xs (groups key value rows) =
        xs.map (fun r => (r, some (key r, byKey key value rows (key r)))) from
    this rows (fun _ h => h)
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro sub
    rw [PostSQLFix.Contracts.Lookup.Proofs.leftJoin_cons, ih (by grind)]
    have h := uniqueMatch key value rows r (sub r (by simp))
    unfold matchesFor at h
    rw [h]
    rfl

example : byKey Prod.fst Prod.snd
    [(none, some 1), (none, some 1), (some 1, some 2), (none, none)] (none : Option Nat) = 1 := by
  decide

end Partition
#print axioms unchangedLabels
#print axioms lookup
#print axioms validAfter
#print axioms lineage
#print axioms Partition.uniqueMatch
#print axioms Partition.exactJoin
end TerminalScopes
