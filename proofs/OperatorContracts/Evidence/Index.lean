import Submission
set_option autoImplicit false
namespace Evidence.Index
open Suite.Bag

/- K represents a canonical comparison class under a single SQL equality
   mode. NULL has no class. This module is for ordinary equality only. -/
variable {L R K : Type} [DecidableEq K]
def supported (rs : List R) (key : R → Option K) (v : Option K) :=
  v.isSome && (rs.map key).contains v

def summary (hasKey : Option K → Bool) (x y : Option K) :=
  x == y || (!hasKey x && !hasKey y)

def eqOn (a : L → Option K) (k : R → Option K) : Pred L R :=
  fun l r => sqlEq (a l) (k r)

def fast (ls : List L) (hasKey : Option K → Bool) (a b : L → Option K) :=
  ls.all (fun l => summary hasKey (a l) (b l)) && ls.any (fun l => hasKey (a l))

def Complete (rs : List R) (k : R → Option K) (h : Option K → Bool) :=
  ∀ x, h x = true ↔ x ≠ none ∧ ∃ r ∈ rs, k r = x

def guarded (p f : Pred L R) : Pred L R := fun l r => sqlAnd (p l r) (f l r)

structure Goals : Prop where
  build : ∀ {R K} [DecidableEq K] rs (k : R → Option K), Complete rs k (supported rs k)
  exact : ∀ {R K} [DecidableEq K] rs (k : R → Option K) h, Complete rs k h →
    ∀ x y, summary h x y = true ↔ ∀ r ∈ rs, sqlEq x (k r) = .yes ↔ sqlEq y (k r) = .yes
  distinguishing : ∀ {R K} [DecidableEq K] rs (k : R → Option K) h, Complete rs k h →
    ∀ x y, summary h x y = false → ∃ r ∈ rs,
      keep (sqlEq x (k r)) ≠ keep (sqlEq y (k r))
  equivalent : ∀ {L R K} [DecidableEq K] ls rs (a b : L → Option K) (k : R → Option K)
    h tag, Complete rs k h →
    fast ls h a b = evidenceOK ⟨tag,eqOn a k,eqOn b k,ls,rs⟩
  permutation : ∀ {L R K} [DecidableEq K] ls ls' rs rs' (a b : L → Option K) (k : R → Option K),
    List.Perm ls ls' → List.Perm rs rs' →
    fast ls (supported rs k) a b = fast ls' (supported rs' k) a b
  suffix : ∀ {L R K T : Type} [DecidableEq K] ls rs (a b : L → Option K) (k : R → Option K)
    h, Complete rs k h → fast ls h a b → ∀ outer f (post : List (L × Option R) → T),
    post (run outer (guarded (eqOn a k) f) ls rs) =
    post (run outer (guarded (eqOn b k) f) ls rs)
  positiveGuard : ∀ {L R K} [DecidableEq K] ls rs (a b : L → Option K) (k : R → Option K)
    h tag f, Complete rs k h → fast ls h a b →
    (evidenceOK ⟨tag,guarded (eqOn a k) f,guarded (eqOn b k) f,ls,rs⟩ = true ↔
    ∃ l ∈ ls, ∃ r ∈ rs, sqlEq (a l) (k r) = .yes ∧ f l r = .yes)
  restrict : ∀ {L R K} [DecidableEq K] ls rs (a b : L → Option K) (k : R → Option K),
    fast ls (supported rs k) a b → ∀ xs ys, xs ⊆ ls → ys ⊆ rs →
    same (eqOn a k) (eqOn b k) xs ys
  universal : ∀ {L K} [DecidableEq K] ls (a b : L → Option K),
    (∀ rs : List (Option K), same (eqOn a id) (eqOn b id) ls rs = true) ↔
    ∀ l ∈ ls, a l = b l
  staleSample : ∃ (a b : Nat → Option Nat), ∃ ls rs more,
    fast ls (supported rs id) a b = true ∧
    same (eqOn a id) (eqOn b id) ls (rs ++ more) = false
  falseWitness : ∃ (a : Nat → Option Nat), ∃ ls rs f tag,
    fast ls (supported rs id) a a = true ∧
    evidenceOK ⟨tag,guarded (eqOn a id) f,guarded (eqOn a id) f,ls,rs⟩ = false
end Evidence.Index
