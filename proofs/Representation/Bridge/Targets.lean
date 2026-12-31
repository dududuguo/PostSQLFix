import Bridge.Rewrite
set_option autoImplicit false
namespace Bridge
open PostSQLFix

/- Each field is a proof obligation. The legacy checker is intentionally
   NOT required to satisfy the new role invariant. -/
structure Representation : Prop where
  visible : ∀ ss a, resolves ss a = true ↔ Visible ss a
  bound : ∀ db ss r, binds db ss r = true ↔ Bound db ss r
  prefixExact : ∀ q, inScope q = true ↔ VisibleAt q
  shapeExact : ∀ q t, skeleton q = skeleton t ↔ Shape q t
  lengths : ∀ q t, Shape q t → (refs q).length = (refs t).length
  positions : ∀ q t r s, (r,s) ∈ pairs q t ↔ Occurs q t r s
  reconstruct : ∀ q t, Shape q t → refs q = refs t → q = t
  roleOrder : ∀ q t, Shape q t → sources q = sources t
  prefixStable : ∀ q t, Shape q t → ∀ i, scopeAt q i = scopeAt t i
  keyStable : ∀ q t, Shape q t → ∀ r, key q r = key t r
  keyInjective : ∀ db q, wellFormed db q → ∀ r s, key q r = key q s → r = s

structure LegacyTargets : Prop where
  grantExact : ∀ gs r t, allowed gs r t = true ↔ Authorized gs r t
  noPermission : ∀ gs r t, grant gs r = none → allowed gs r t = true → r = t
  lastWriter : ∀ gs g, grant (gs ++ [g]) g.site = some g
  consistent : ∀ q t, uniform (pairs q t) = true ↔ Uniform q t
  counterExact : ∀ q t, noExtraLoops q t = true ↔
    ∀ r, (loops t).count r ≤ (loops q).count r
  correspondence : ∀ gs q t, current gs q t = true ↔ Legacy gs q t
  protectedSite : ∀ gs q t r s, current gs q t = true →
    Occurs q t r s → grant gs r = none → r = s
  noErasure : ∀ gs q t, current gs q t = true → gs = [] → q = t
  sameTarget : ∀ db gs q t r u a b, wellFormed db q → current gs q t = true →
    key q r = key q u → Occurs q t r a → Occurs q t u b → a = b

structure JoinTargets : Prop where
  edgeExact : ∀ ss a e f, link ss a e f = true ↔ EdgeRel ss a e f
  graphExact : ∀ q t, Shape q t → (joinsOK q t = true ↔ JoinRel q t)
  characterization : ∀ db gs q t, strict db gs q t = true ↔ Admissible db gs q t
  refines : ∀ db gs q t, strict db gs q t = true → current gs q t = true
  unchangedVisible : ∀ ss a e f, link ss a e f = true →
    Visible ss e.lhs.role → Visible ss e.rhs.role →
    f.lhs.role = e.lhs.role ∧ f.rhs.role = e.rhs.role
  connects : ∀ db gs q t (i k : Nat) j l e f a b,
    strict db gs q t = true → q.joins[i]? = some j → t.joins[i]? = some l →
    j.terms[k]? = some e → l.terms[k]? = some f →
    Visible (scopeAt q i) a → Visible (scopeAt q i) b → Connects e a b → Connects f a b
  noCollapse : ∀ ss a e f, link ss a e f = true → e ≠ f → f.lhs.role ≠ f.rhs.role
  noFuture : ∀ ss a e f, link ss a e f = true → e ≠ f →
    Visible ss f.lhs.role ∧ Visible ss f.rhs.role
  stillJoins : ∀ ss a e f, link ss a e f = true → e ≠ f →
    f.lhs.role = a ∨ f.rhs.role = a
  validSlotsFixed : ∀ db gs q t r s, strict db gs q t = true →
    Occurs q t r s → Bound db (sources q) r → r = s
  destination : ∀ db gs q t r s, strict db gs q t = true →
    Occurs q t r s → r ≠ s → Bound db (sources t) s
  noNewFaults : ∀ db gs q t, strict db gs q t = true → active db t ⊆ active db q
  noOpOrDecrease : ∀ db gs q t, strict db gs q t = true → q ≠ t →
    (active db t).card < (active db q).card

structure KernelTargets : Prop where
  detection : ∀ db q k, k ∈ active db q ↔
    ∃ r ∈ refs q, ¬ Bound db (sources q) r ∧ key q r = k
  editExact : ∀ q t r, r ∈ edits q t ↔ ∃ s, Occurs q t r s ∧ r ≠ s
  eligible : ∀ db gs q t, strict db gs q t = true → edits q t ⊆ available db q
  nonempty : ∀ db gs q t, strict db gs q t = true → q ≠ t → (edits q t).Nonempty
  analyzer : ∀ db g, A1 (env db g) (spec db g)
  checker : ∀ db g, P2 (env db g) (spec db g)
  recognizes : ∀ db g, SearchComplete (env db g) (spec db g)
  exactGate : ∀ db g, GateExact (env db g) (spec db g)
  safety : ∀ db g, Runtime1 (env db g) (spec db g)
  halting : ∀ db g, Runtime2 (env db g)
  unconditional : ∀ db g K c es d, WF (env db g) c.state →
    Execution (env db g) K c es d → Trace (env db g) (spec db g) K c es d
  originFree : ∀ db g s t a b,
    gate (env db g) s (.candidate t a) = gate (env db g) s (.candidate t b)

structure RuntimeTargets : Prop where
  assess : ∀ v h w, progress v h w = true ↔
    (w.toFinset.card < v.toFinset.card ∧ Disjoint w.toFinset h.toFinset)
  rememberExact : ∀ h v w, (remember h v w).toFinset =
    h.toFinset ∪ (v.toFinset \ w.toFinset)
  adapter : ∀ db g s t o z,
    (∃ u, step db (g s.sql) s t o z = some u) ↔
    kernelAccept db g s t o ∧ (active db t = ∅ → executed z = true)
  nextState : ∀ db g s t o z u, step db (g s.sql) s t o z = some u →
    gate (env db g) (embed db s) (.candidate t o) = .accept (edits s.sql t) (embed db u)
  advance : ∀ db g s t, Trail db g s t → (active db t.sql).card < (active db s.sql).card
  neverReturn : ∀ db g s t, Reach db g s t → Disjoint s.history.toFinset (active db s.sql) →
    Disjoint s.history.toFinset (active db t.sql)
  interval : ∀ db g s t u k, Reach db g s t → Reach db g t u →
    k ∈ active db s.sql → k ∈ active db u.sql → k ∈ active db t.sql
  monotoneHistory : ∀ db g s t, Reach db g s t → s.history.toFinset ⊆ t.history.toFinset
  noDraftPrivilege : ∀ db gs s t o o' z, step db gs s t o z = step db gs s t o' z
  noUncheckedClean : ∀ db gs s t o z u, step db gs s t o z = some u →
    active db t = ∅ → z = .empty ∨ z = .rows
  publicationIff : ∀ p r, publish p (some r) ≠ p.original ↔ Public p r
  failClosed : ∀ p r, (¬ ∃ a, r = some a ∧ Public p a) → publish p r = p.original
  noPartial : ∀ p r, p.active ≠ [] → publish p r = p.original

structure Targets : Prop where
  representation : Representation
  reconstruction : RewriteTargets
  legacy : LegacyTargets
  joins : JoinTargets
  kernel : KernelTargets
  runtime : RuntimeTargets
end Bridge
