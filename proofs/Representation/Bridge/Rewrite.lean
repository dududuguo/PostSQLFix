import Bridge.KernelLink
set_option autoImplicit false
namespace Bridge

/-- Replay on the *old* syntax. No output expression is copied from a draft.
    Repeated occurrences share one edit; a partial match is not a witness. -/
abbrev Script := List (Ref × Ref)
def subst (xs : Script) (r : Ref) : Ref :=
  match xs.find? (fun p => p.1 == r) with
  | none => r
  | some p => p.2

def rewriteEdge (f : Ref → Ref) (e : Edge) : Edge := ⟨f e.lhs, f e.rhs⟩
def rewriteQuery (q : Query) (f : Ref → Ref) : Query :=
  {q with
   items := q.items.map fun a => {a with arg := f a.arg}
   joins := q.joins.map fun j => {j with terms := j.terms.map (rewriteEdge f)}
   filters := q.filters.map fun a => {a with arg := f a.arg}
   groups := q.groups.map f}

def script (q t : Query) : Script := ((pairs q t).filter fun p => p.1 != p.2).eraseDups
def rebuild (q t : Query) : Query := rewriteQuery q (subst (script q t))

/-- Constructive witnesses for the edit span. No authorization is inferred
    just because reconstruction succeeds. -/
structure RewriteTargets : Prop where
  traversal : ∀ q f, refs (rewriteQuery q f) = (refs q).map f
  shape : ∀ q f, Shape q (rewriteQuery q f)
  identity : ∀ q, rewriteQuery q id = q
  composition : ∀ q f g, rewriteQuery (rewriteQuery q f) g = rewriteQuery q (g ∘ f)
  protectedSite : ∀ xs r, (∀ s, (r,s) ∉ xs) → subst xs r = r
  matchScript : ∀ q t r s, Uniform q t → Occurs q t r s → subst (script q t) r = s
  retained : ∀ q t r, r ∉ edits q t → subst (script q t) r = r
  exactImage : ∀ q t, rebuild q t = t ↔ Shape q t ∧ Uniform q t
  noSplice : ∀ gs q t, current gs q t = true → rebuild q t = t
  required : ∀ q t f, rewriteQuery q f = t → ∀ r ∈ edits q t, f r ≠ r
  idempotent : ∀ db gs q t, strict db gs q t = true →
    rewriteQuery t (subst (script q t)) = t
  orderIndependent : ∀ q t xs, Uniform q t → xs.Perm (script q t) →
    rewriteQuery q (subst xs) = rebuild q t

end Bridge
