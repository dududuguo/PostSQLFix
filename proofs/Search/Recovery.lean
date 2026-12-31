import Submission
set_option autoImplicit false
namespace Recovery
open Suite PostSQLFix.Transport

/- A speculative path is a sequence of successful calls to the original gate.
   Its root may itself be a previously reached session. Neither copying a
   cursor nor returning to a parent is a repair transition. -/
inductive Path (E : Environment) (start : Session) : Session → Prop
  | root : Path E start start
  | step {s t a r} : Path E start s → accept E s a r = some t → Path E start t

variable {E : Environment} {s t u : Session}

theorem origin (p : Path E s t) : t.initial = s.initial := by
  induction p with
  | root => rfl
  | step _ h ih => exact (Suite.Solution.all.integration.sourceIdentity _ _ _ _ _ h).2.1.trans ih

theorem sync (p : Path E s t) (h : synced E s) : synced E t := by
  cases p with
  | root => exact h
  | step _ a => exact Suite.Solution.all.integration.fresh _ _ _ _ _ a

theorem history (p : Path E s t) : s.ledger.history ⊆ t.ledger.history := by
  induction p with
  | root => exact fun _ h => h
  | step _ a ih =>
    rw [Suite.Solution.all.integration.retirement _ _ _ _ _ a]
    exact fun _ h => Finset.mem_union_left _ (ih h)

theorem noReplay (p : Path E s t) (h : synced E s) :
    Disjoint (active t.ledger) s.ledger.history :=
  (sync p h).2.mono_right (history p)

theorem locks (p : Path E s t) (x k) (hx : s.ledger.names x = some k) :
    t.ledger.names x = some k := by
  induction p with
  | root => exact hx
  | step _ a ih => exact Suite.Solution.all.integration.locks _ _ _ _ _ a x k ih

/- In particular a retired violation remains excluded after arbitrary
   further attempts and a fork at any descendant of the retirement. -/
theorem crossRound (p : Path E s t) (q : Path E t u) (h : synced E s) :
    Disjoint (active u.ledger) t.ledger.history := noReplay q (sync p h)

theorem branchLocal {a b r r'} (ha : accept E s a r = some t)
    (hb : accept E s b r' = some u) (k)
    (fresh : k ∉ s.ledger.history) (lost : k ∈ t.ledger.history) (live : k ∈ active u.ledger) :
    k ∈ active s.ledger ∧ k ∉ u.ledger.history := by
  rw [Suite.Solution.all.integration.retirement _ _ _ _ _ ha] at lost
  rw [Suite.Solution.all.integration.retirement _ _ _ _ _ hb]
  simp [fresh,live] at lost ⊢
  exact lost.1

theorem partialHidden {a r} (h : accept E s a r = some t) (dirty : active t.ledger ≠ ∅) :
    t.ticket = none ∧ output E t = s.initial :=
  Suite.Solution.all.integration.partialNoTicket _ _ _ _ _ h dirty

theorem published {a r} (p : Path E s t) (h : accept E t a r = some u)
    (clean : active u.ledger = ∅) :
    ∃ proof, r = some proof ∧ u.ticket = some proof ∧ proof.origin = s.initial ∧
      proof.sql = u.current ∧ proof.executor = E.executor ∧ proof.snapshot = E.snapshot ∧
      (proof.result = .rows ∨ proof.result = .empty) ∧ output E u = u.current := by
  have hd := Suite.Solution.all.integration.receipt _ _ _ _ _ h clean
  rw [origin p, ← (Suite.Solution.all.integration.sourceIdentity _ _ _ _ _ h).2.2] at hd
  exact hd

/- Shared counters indexed by the source SQL key, not by a copied monitor.
   hard includes the original attempts. extra only bounds new attempts. -/
structure Limits where
  perState : Nat
  hard : Nat
  extra : Nat
structure Bills where
  spent : Nat
  used : Nat → Nat
  trials : Nat

def valid (l : Limits) (b : Bills) :=
  b.spent ≤ l.hard ∧ b.trials ≤ l.extra ∧ ∀ k, b.used k ≤ l.perState

def debit (l : Limits) (b : Bills) (k : Nat) : Option Bills :=
  if b.spent < l.hard ∧ b.trials < l.extra ∧ b.used k < l.perState then
    some ⟨b.spent+1,fun j => if j=k then b.used j+1 else b.used j,b.trials+1⟩
  else none

theorem charge {l b k c} (a : debit l b k = some c) :
    c.spent = b.spent+1 ∧ c.trials = b.trials+1 ∧
    ∀ j, c.used j = b.used j + if j=k then 1 else 0 := by
  unfold debit at a
  split at a
  · cases a
    refine ⟨rfl,rfl,?_⟩
    intro j; by_cases h : j = k <;> simp [h]
  · contradiction

theorem cap {l b k c} (a : debit l b k = some c) (ok : valid l b) : valid l c := by
  obtain ⟨x,y,z⟩ := charge a
  unfold debit at a
  split at a
  · refine ⟨by omega, by omega, ?_⟩
    intro j
    rw [z]; split
    · subst j; omega
    · simpa using ok.2.2 j
  · contradiction

/- Only charged transitions create a child. Rejection leaves the archive
   unchanged; a sibling can be explored only from a stored session. -/
structure Search where
  saved : List Session
  bill : Bills

variable {l : Limits} {key : Tree → Nat}
inductive Move (E : Environment) (l : Limits) (key : Tree → Nat) : Search → Search → Prop
  | attempt {xs b c s} (a : Offer) (r : Option ProofOfRun) :
    s ∈ xs → debit l b (key s.current) = some c →
    Move E l key ⟨xs,b⟩ ⟨(accept E s a r).toList ++ xs,c⟩

inductive Walk (E : Environment) (l : Limits) (key : Tree → Nat) (x : Search) : Nat → Search → Prop
  | nil : Walk E l key x 0 x
  | more {n y z} : Walk E l key x n y → Move E l key y z → Walk E l key x (n+1) z

variable {x y : Search} {n : Nat}
theorem accounting (w : Walk E l key x n y) (ok : valid l x.bill) :
    valid l y.bill ∧ y.bill.spent = x.bill.spent + n ∧ y.bill.trials = x.bill.trials + n ∧
    ∀ j, x.bill.used j ≤ y.bill.used j := by
  induction w with
  | nil => exact ⟨ok,rfl,rfl,fun _ => le_rfl⟩
  | more _ m ih =>
    cases m with
    | attempt _ _ _ a =>
      obtain ⟨v,e,t,f⟩ := ih
      obtain ⟨g,h,i⟩ := charge a
      refine ⟨cap a v,?_,?_,?_⟩
      · exact g.trans (congrArg Nat.succ e)
      · exact h.trans (congrArg Nat.succ t)
      · intro j; exact (f j).trans ((i j).symm ▸ Nat.le_add_right _ _)

theorem bounded (w : Walk E l key x n y) (ok : valid l x.bill) :
    n ≤ min (l.hard - x.bill.spent) (l.extra - x.bill.trials) := by
  obtain ⟨⟨h,k,_⟩,hs,ht,_⟩ := accounting w ok
  omega

theorem archive (w : Walk E l key x n y) (init : ∀ a ∈ x.saved, Path E s a) :
    ∀ a ∈ y.saved, Path E s a := by
  induction w with
  | nil => exact init
  | more _ m ih =>
    cases m with
    | attempt a r source _ =>
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · exact Path.step (ih _ source) (Option.mem_toList.mp h)
      · exact ih _ h

#print axioms origin
#print axioms sync
#print axioms history
#print axioms noReplay
#print axioms locks
#print axioms crossRound
#print axioms branchLocal
#print axioms partialHidden
#print axioms published
#print axioms charge
#print axioms cap
#print axioms accounting
#print axioms bounded
#print axioms archive
end Recovery
