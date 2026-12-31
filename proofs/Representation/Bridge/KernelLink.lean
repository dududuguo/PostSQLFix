import Bridge.Contract
import PostSQLFix

set_option autoImplicit false
namespace Bridge
open PostSQLFix

/-- One operator per changed source reference, even if repeated.
    A policy supplies the original analyzer's diagnostics, not a candidate's. -/
abbrev Policy := Query → Grants
def active (db : Catalog) (q : Query) : Finset Key := (faults db q).toFinset
def analyze (db : Catalog) (q : Query) : Option (Finset Key) :=
  if wellFormed db q && inScope q then some (active db q) else none
def available (db : Catalog) (q : Query) : Finset Ref :=
  ((refs q).filter fun r => !binds db (sources q) r).toFinset
def edits (q t : Query) : Finset Ref :=
  (((pairs q t).filter fun p => p.1 != p.2).map Prod.fst).toFinset

def env (db : Catalog) (g : Policy) : Env Query Key Ref Origin where
  analyze := analyze db
  candidateOps := available db
  enumerate := fun q t _ => [edits q t]
  planCheck := fun q t L => decide (L = edits q t) && strict db (g q) q t

def Plan (db : Catalog) (gs : Grants) (q t : Query) (L : Finset Ref) : Prop :=
  Admissible db gs q t ∧
  ∀ r, r ∈ L ↔ ∃ s, Occurs q t r s ∧ r ≠ s

def spec (db : Catalog) (g : Policy) : Spec Query Key Ref Ref where
  obligation := fun q r => r ∈ refs q
  holds := fun q r => Bound db (sources q) r
  key := key
  planRel := fun q t => Plan db (g q) q t

def embed (db : Catalog) (s : Run) : State Query Key :=
  ⟨s.sql,active db s.sql,s.history.toFinset⟩

def kernelAccept (db : Catalog) (g : Policy) (s : Run) (t : Query) (o : Origin) : Prop :=
  ∃ L u, gate (env db g) (embed db s) (.candidate t o) = .accept L u

def Trail (db : Catalog) (g : Policy) : Run → Run → Prop :=
  fun s u => ∃ t o status, step db (g s.sql) s t o status = some u

inductive Reach (db : Catalog) (g : Policy) : Run → Run → Prop
  | refl (s) : Reach db g s s
  | push {s u v} : Reach db g s u → Trail db g u v → Reach db g s v

end Bridge
