import Std

namespace ArchivedDecision

-- The caller still verifies the chosen candidate. No routine here creates
-- an SQL edit. A missing generation and an explicit stop are different.
inductive Answer where
  | draft (text : String)
  | incomplete
  | abstained
  deriving DecidableEq

def decode (recorded : Option String) (explicitStop : Bool) : Answer :=
  match recorded with
  | some text => if text ≠ "" then .draft text
                 else if explicitStop then .abstained else .incomplete
  | none => if explicitStop then .abstained else .incomplete

theorem noStopWhenMissing (text : Option String) :
    decode text false ≠ .abstained := by
  cases text <;> simp [decode]
  split <;> simp

theorem noFabricatedDraft (text : Option String) (stop : Bool) (s : String)
    (h : decode text stop = .draft s) : text = some s ∧ s ≠ "" := by
  cases text <;> simp [decode] at h <;> grind

-- The first key is the original proposal text. The second is a
-- compatibility witness for a unique grouped lookup. Its construction
-- requires the original serializer and a typed AST comparison.
structure Key where
  exactText : String
  previous : Option String

def compatible (s : String) (k : Key) : Bool :=
  k.exactText == s || k.previous == some s

def recover (s : String) (ks : List Key) : Option Key :=
  match ks.filter (compatible s) with
  | [k] => some k
  | _ => none

theorem listed (s : String) (ks : List Key) (k : Key)
    (h : recover s ks = some k) : k ∈ ks ∧ (k.exactText = s ∨ k.previous = some s) := by
  have ok : ks.filter (compatible s) = [k] := by
    unfold recover at h
    split at h <;> grind
  have m : k ∈ ks.filter (compatible s) := by simp [ok]
  simpa [compatible] using m

theorem ambiguous (s : String) (ks : List Key)
    (more : 1 < (ks.filter (compatible s)).length) : recover s ks = none := by
  unfold recover
  split <;> simp_all

theorem stale (s : String) (ks : List Key)
    (no : ∀ k ∈ ks, k.exactText ≠ s ∧ k.previous ≠ some s) : recover s ks = none := by
  cases e : recover s ks with
  | none => rfl
  | some k =>
    obtain ⟨h,alt⟩ := listed s ks k e
    exact False.elim (alt.elim (no k h).1 (no k h).2)

#print axioms noStopWhenMissing
#print axioms noFabricatedDraft
#print axioms listed
#print axioms ambiguous
#print axioms stale
end ArchivedDecision
