/- The SQL adapter supplies index eligibility and rendered identifiers.
   No partial primary index may re-enter via column metadata. -/
namespace CatalogFallback

def keys (independent : List (List Nat)) (primary : Option (List Nat))
    (excluded : Bool) := independent ++ if excluded then [] else primary.toList

theorem no_fallback (independent : List (List Nat)) (primary : Option (List Nat)) :
    keys independent primary true = independent := by simp [keys]

theorem independent_kept (ks : List (List Nat)) (p : Option (List Nat)) (e : Bool)
    (k : List Nat) (h : k ∈ ks) : k ∈ keys ks p e := by simp [keys, h]

def reads (tokens quoted : List Nat) := tokens ++ quoted

theorem covers_quoted (tokens quoted : List Nat) (c : Nat) (h : c ∈ quoted) :
    c ∈ reads tokens quoted := by simp [reads,h]

theorem conservative (tokens quoted actual : List Nat)
    (covers : ∀ c ∈ actual, c ∈ quoted) (row other : Nat → Nat)
    (same : ∀ c ∈ reads tokens quoted, row c = other c) :
    ∀ c ∈ actual, row c = other c :=
  fun c h => same c (covers_quoted tokens quoted c (covers c h))

#print axioms no_fallback
#print axioms independent_kept
#print axioms covers_quoted
#print axioms conservative
end CatalogFallback
