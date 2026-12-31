import Submission
set_option autoImplicit false
namespace NameOrder
open Suite

/- The adapter must provide all local roles (including repeated uses of
   the same producer). Origin means a physical table reached by following
   single-input, name-preserving projections. Unknown lineage abstains.
   Each occurrence has its own already visibility-filtered lexical chain. -/
structure Use where
  col : String
  chain : Chain
  deriving Lean.FromJson

def usable (old : String) (s : Source) (u : Use) : Bool :=
  resolve u.chain ⟨old,u.col⟩ == .absent &&
  resolve u.chain ⟨s.role,u.col⟩ == .found 0 s

def plan (level : Level) (old : String) (uses : List Use) : Option Source :=
  if old == "" || uses.isEmpty || level.any (fun s => s.role == old) then none
  else match level.filter (fun s => s.origin == old) with
  | [s] => if s.role != "" && uses.all (usable old s) then some s else none
  | _ => none

def Fits (old : String) (s : Source) (u : Use) : Prop :=
  resolve u.chain ⟨old,u.col⟩ = .absent ∧
  resolve u.chain ⟨s.role,u.col⟩ = .found 0 s

theorem exact (l old us s) : plan l old us = some s ↔
    old ≠ "" ∧ us ≠ [] ∧ (∀ t ∈ l, t.role ≠ old) ∧
    l.filter (fun t => t.origin == old) = [s] ∧
    s.role ≠ "" ∧ ∀ u ∈ us, Fits old s u := by
  unfold plan
  split
  · rename_i h
    simp at h
    grind
  · rename_i h
    simp at h
    split
    · rename_i t ht
      simp [usable,Fits,List.all_eq_true]
      grind
    · grind

theorem origin {l old us s} (h : plan l old us = some s) :
    s ∈ l ∧ s.origin = old ∧ ∀ t ∈ l, t.origin = old → t = s := by
  have e := ((exact l old us s).mp h).2.2.2.1
  have mem : s ∈ l.filter (fun t => t.origin == old) := by simp [e]
  simp at mem
  refine ⟨mem.1,mem.2,?_⟩
  intro t ht ho
  have : t ∈ l.filter (fun t => t.origin == old) := by simp [ht,ho]
  simpa [e] using this

theorem selfJoin {l : Level} {old : String} {us : List Use} {a b : Source} (ha : a ∈ l) (hb : b ∈ l)
    (h1 : a.origin = old) (h2 : b.origin = old) (h : a ≠ b) :
    plan l old us = none := by
  cases he : plan l old us with
  | none => rfl
  | some s =>
    have u := (origin he).2.2
    exact (h ((u a ha h1).trans (u b hb h2).symm)).elim

theorem shadow {l : Level} {old : String} {us : List Use} {t : Source} (ht : t ∈ l) (h : t.role = old) :
    plan l old us = none := by simp [plan,List.any_eq_true,show ∃ s ∈ l, s.role = old from ⟨t,ht,h⟩]

theorem everyUse {l old us s} (h : plan l old us = some s) :
    ∀ u ∈ us, Fits old s u := ((exact l old us s).mp h).2.2.2.2.2

theorem noOuter {l old us s} (h : plan l old us = some s) (u) (hu : u ∈ us) (tail) :
    resolve (u.chain ++ tail) ⟨s.role,u.col⟩ = .found 0 s :=
  Suite.Solution.all.scope.irrelevantTail _ _ _ _ tail (everyUse h u hu).2

theorem order {us vs : List Use} (h : us.Perm vs) (l old s) :
    plan l old us = some s ↔ plan l old vs = some s := by
  rw [exact, exact]
  have he : us = [] ↔ vs = [] := by
    have hl := h.length_eq
    simpa using (show us.length = 0 ↔ vs.length = 0 by rw [hl])
  simp only [ne_eq,he,h.mem_iff]

theorem preserve {l old us s} (h : plan l old us = some s) (extra)
    (ok : ∀ u ∈ extra, Fits old s u) : plan l old (us ++ extra) = some s := by
  obtain ⟨a,b,c,d,e,f⟩ := (exact l old us s).mp h
  exact (exact ..).mpr ⟨a,by simp [b],c,d,e,fun u hu =>
    (List.mem_append.mp hu).elim (f u) (ok u)⟩

/- A projection layer has no computed/renamed slots in the adapter.
   Each layer must expose every requested name, including intermediate ones. -/
def transparent (base : List String) : List (List String) → Bool
  | [] => true
  | cols :: rest => !cols.isEmpty && decide cols.Nodup &&
    cols.all (fun c => base.contains c) && transparent cols rest

theorem lineage {base layers} (ok : transparent base layers = true) :
    ∀ cols ∈ layers, cols.Nodup ∧ cols ⊆ base := by
  induction layers generalizing base with
  | nil => simp
  | cons xs ys ih =>
    simp only [transparent,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
      decide_eq_true_eq] at ok
    have sub : xs ⊆ base := fun c h => ok.1.2 c h
    intro cols hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact ⟨ok.1.1.2,sub⟩
    · obtain ⟨hn,hs⟩ := ih ok.2 cols h
      exact ⟨hn,hs.trans sub⟩

theorem noResurrection {base layers cols} (ok : transparent base layers = true)
    (hm : cols ∈ layers) {c : String} (h : c ∉ base) : c ∉ cols :=
  fun hc => h ((lineage ok cols hm).2 hc)

#print axioms lineage
#print axioms noResurrection
#print axioms exact
#print axioms origin
#print axioms selfJoin
#print axioms shadow
#print axioms everyUse
#print axioms noOuter
#print axioms order
#print axioms preserve
end NameOrder
