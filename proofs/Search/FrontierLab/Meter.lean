import Recovery
set_option autoImplicit false
namespace FrontierLab.Meter
open Suite PostSQLFix.Transport Recovery

/- Hard limit from the original job. Recovery cannot increase it.
   Lists contain source keys in chronological order, including refusals. -/
structure Policy where
  perState : Nat
  depth : Nat
  extra : Nat
  jobCap : Option Nat
  requestCap : Option Nat
  deriving Lean.FromJson, Lean.ToJson, DecidableEq

def clamp (n : Nat) (cap : Option Nat) := min n (cap.getD n)

def limits (p : Policy) (initial : Nat) : Limits :=
  ⟨p.perState,clamp (clamp (min initial p.depth * p.perState) p.jobCap) p.requestCap,p.extra⟩

def bills (prior fresh : List Nat) : Bills :=
  ⟨prior.length + fresh.length, fun i => prior.count i + fresh.count i, fresh.length⟩

def Fits (l : Limits) (xs ys : List Nat) : Prop :=
  xs.length + ys.length ≤ l.hard ∧ ys.length ≤ l.extra ∧
    ∀ i, xs.count i + ys.count i ≤ l.perState

def pay (l : Limits) (b : Bills) (ks : List Nat) := ks.foldlM (debit l) b

def run (l : Limits) (xs ys : List Nat) := pay l (bills xs []) ys

def rename (f : Nat → Nat) (ks : List Nat) := ks.map f

structure Goals : Prop where
  caps : ∀ p n x, x ≤ (limits p n).hard ↔
    x ≤ n*p.perState ∧ x ≤ p.depth*p.perState ∧
    (∀ c, p.jobCap = some c → x ≤ c) ∧ (∀ c, p.requestCap = some c → x ≤ c)
  exhausted : ∀ l xs ys k, debit l (bills xs ys) k = none ↔
    l.hard ≤ xs.length + ys.length ∨ l.extra ≤ ys.length ∨ l.perState ≤ xs.count k + ys.count k
  one : ∀ l xs ys k c, debit l (bills xs ys) k = some c ↔
    xs.length + ys.length < l.hard ∧ ys.length < l.extra ∧ xs.count k + ys.count k < l.perState ∧
    c = bills xs (ys ++ [k])
  split : ∀ l b xs ys, pay l b (xs ++ ys) = (pay l b xs).bind (fun c => pay l c ys)
  suffix : ∀ l xs ys zs, Fits l xs ys →
    ((pay l (bills xs ys) zs).isSome = true ↔ Fits l xs (ys ++ zs))
  reconstruction : ∀ l xs ys c, run l xs ys = some c → c = bills xs ys
  feasible : ∀ l xs ys, Fits l xs [] → ((run l xs ys).isSome = true ↔ Fits l xs ys)
  prefixClosed : ∀ l xs ys zs, ys.Sublist zs → Fits l xs zs → Fits l xs ys
  order : ∀ l xs ys zs, Fits l xs [] → ys.Perm zs → run l xs ys = run l xs zs
  noRefund : ∀ l xs ys zs k, Fits l xs ys → xs.count k + ys.count k = l.perState →
    k ∈ zs → run l xs (ys ++ zs) = none
  capTight : ∀ l xs ys k, Fits l xs ys → ¬ Fits l xs (ys ++ [k]) →
    xs.length + ys.length = l.hard ∨ ys.length = l.extra ∨ xs.count k + ys.count k = l.perState
  smaller : ∀ l l' xs ys, l'.perState ≤ l.perState → l'.hard ≤ l.hard → l'.extra ≤ l.extra →
    Fits l' xs ys → Fits l xs ys
  coarseSafe : ∀ l f xs ys, Fits l (rename f xs) (rename f ys) → Fits l xs ys
  injective : ∀ l f xs ys, Function.Injective f →
    (Fits l (rename f xs) (rename f ys) ↔ Fits l xs ys)
  falseBlock : ∃ l xs ys f, Fits l xs ys ∧ Fits l (rename f xs) [] ∧
    run l (rename f xs) (rename f ys) = none
  resetBug : ∃ l xs ys zs, Fits l xs (ys ++ zs) ∧
    (run l xs ys).isSome ∧ (run l xs zs).isSome ∧
    (run l xs (ys ++ zs ++ zs)).isSome = false ∧ zs ≠ []
end FrontierLab.Meter
