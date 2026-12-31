import Explorer
set_option autoImplicit false

/- Optional proof obligations for the explorer itself. No model-specific
   SQL assumptions, no assumption that bucket is injective. -/
namespace MC.Spec
variable {S A : Type} (m : Model S A)

/-- Only the last edge may fail. Action names identify choices within
    one source state, not necessarily across different states. -/
inductive Walk : S → List String → S → Prop
  | nil (s) : Walk s [] s
  | cons {s a rest t} (enabled : a ∈ m.actions s) (ok : (m.step s a).error = none)
      (tail : Walk (m.step s a).next rest t) : Walk s (m.label a :: rest) t

def Counterexample (f : Failure) :=
  ∃ s path a, Walk m m.initial path s ∧ a ∈ m.actions s ∧
    f.path = path ++ [m.label a] ∧ (m.step s a).error = some f.reason

def Alphabet :=
  ∀ s, ((m.actions s).map m.label).Nodup ∧
    ∀ a ∈ m.actions s, m.label a ≠ "" ∧ (m.label a).contains ',' = false

def SafeThrough (d : Nat) :=
  ∀ f, Counterexample m f → d < f.path.length

def Within (d : Nat) (s : S) :=
  ∃ path, Walk m m.initial path s ∧ path.length ≤ d

structure Targets [DecidableEq S] : Prop where
  exact : ∀ depth, Alphabet m →
    ((explore m depth).failure = none ↔ SafeThrough m depth)
  witness : ∀ depth f, Alphabet m → (explore m depth).failure = some f →
    Counterexample m f ∧ f.path.length ≤ depth
  minimal : ∀ depth f g, Alphabet m → (explore m depth).failure = some f →
    Counterexample m g → f.path.length ≤ g.path.length
  replayable : ∀ f, Alphabet m → Counterexample m f →
    ∃ r, replay m f.path = .ok r ∧ r.failure = some f
  closure : ∀ d, Alphabet m → (explore m d).failure = none →
    (explore m d).frontier = 0 → ∀ k, SafeThrough m k
  count : ∀ d, Alphabet m → (explore m d).failure = none →
    ∃ xs : List S, xs.Nodup ∧ (∀ s, s ∈ xs ↔ Within m d s) ∧ xs.length = (explore m d).states
  collisionSafe : ∀ d (bucket : S → String), explore m d = explore {m with bucket} d

def SearchCorrect : Prop :=
  ∀ (S A : Type) [DecidableEq S] (system : Model S A), Targets system
end MC.Spec
