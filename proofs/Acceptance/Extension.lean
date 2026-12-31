import Kernel
set_option autoImplicit false

/- Proof obligations for registering a family of new rules. Families must
   share one observation semantics. The existing diff enumerator stays fixed.
   Changing the analyzer, menu of old rules, or proposal stream is a different
   migration and does not enjoy this conservativity theorem. -/
namespace AbstractAC.Registry
open AC
variable {Q A F R S L V : Type}

def combine (s : Contract Q R L V) (t : Contract Q S L V) :
    Contract Q (Sum R S) L V where
  read := s.read
  grant q := Sum.elim (s.grant q) (t.grant q)
  writable q := Sum.elim (s.writable q) (t.writable q)
  effect x := Sum.elim (s.effect x) (t.effect x)
  keep x := Sum.elim (s.keep x) (t.keep x)

def extend (c : LocalChecks Q R L) (d : LocalChecks Q S L) :
    LocalChecks Q (Sum R S) L where
  changes := c.changes
  granted q := Sum.elim (c.granted q) (d.granted q)
  writes q := Sum.elim (c.writes q) (d.writes q)
  applyOK x := Sum.elim (c.applyOK x) (d.applyOK x)
  holds x := Sum.elim (c.holds x) (d.holds x)

def embed (tag : R → S) (xs : Plan Q R) : Plan Q S :=
  xs.map fun a => ⟨tag a.op,a.after⟩

def upgrade (i : Instance Q A F R L V) (t : Contract Q S L V)
    (d : LocalChecks Q S L) : Instance Q A F (Sum R S) L V :=
  { i with contract := combine i.contract t
           checks := extend i.checks d
           plan := fun q a => embed Sum.inl (i.plan q a) }

variable [DecidableEq Q] [DecidableEq F]
structure Targets : Prop where
  sum : ∀ (Q R S L V : Type) (s : Contract Q R L V) (t : Contract Q S L V)
    (c : LocalChecks Q R L) (d : LocalChecks Q S L),
    RuleLaws s c → RuleLaws t d → (∀ q l, s.read q l = t.read q l) →
    RuleLaws (combine s t) (extend c d)
  left : ∀ (Q R S L : Type) [DecidableEq Q] (c : LocalChecks Q R L)
    (d : LocalChecks Q S L) q y p,
    Check.plan (extend c d) q y (embed Sum.inl p) = Check.plan c q y p
  right : ∀ (Q R S L V : Type) [DecidableEq Q] (s : Contract Q R L V)
    (t : Contract Q S L V) (c : LocalChecks Q R L) (d : LocalChecks Q S L),
    RuleLaws s c → RuleLaws t d → (∀ q l, s.read q l = t.read q l) →
    ∀ q y p, Check.plan (extend c d) q y (embed Sum.inr p) = Check.plan d q y p
  oldStreams : ∀ (Q A F R S L V : Type) [DecidableEq Q] [DecidableEq F]
    (i : Instance Q A F R L V) (t : Contract Q S L V) (d : LocalChecks Q S L) xs,
    monitor i.job (services (upgrade i t d)) xs = monitor i.job (services i) xs
  oldMeaning : ∀ (Q A F R S L V : Type) (i : Instance Q A F R L V)
    (t : Contract Q S L V) (d : LocalChecks Q S L) xs sql,
    Accept i.job (meaning (upgrade i t d)) xs sql ↔ Accept i.job (meaning i) xs sql
end AbstractAC.Registry
