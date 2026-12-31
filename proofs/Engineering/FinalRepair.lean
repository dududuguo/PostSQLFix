import FidelityAnswer
open Suite Recovery PostSQLFix.Transport
open Fidelity.Path (Input Cursor fresh)
set_option autoImplicit false

namespace FinalRepair
-- The menu is reconstructed from the committed analysis, not the draft.
-- `debit` happens even when the candidate cannot be installed.
def close (E : Environment) (p : Fidelity.Path.Cursor) (menu : List Offer) (a : Input) : Option Session :=
  if fresh p.visited a ∧ a.trial.offer ∈ menu then
    (accept E p.session a.trial.offer a.trial.proofOfRun).filter fun t =>
      decide (active t.ledger = ∅)
  else none

def attempt (E : Environment) (lim : Limits) (b : Bills) (p : Fidelity.Path.Cursor)
    (menu : List Offer) (a : Input) : Option (Bills × Option Session) :=
  (debit lim b a.src).map fun c => (c,close E p menu a)

theorem exactClose {E p menu a t} : close E p menu a = some t ↔
    fresh p.visited a = true ∧ a.trial.offer ∈ menu ∧
    accept E p.session a.trial.offer a.trial.proofOfRun = some t ∧ active t.ledger = ∅ := by
  unfold close
  split
  · rename_i h
    rw [Option.filter_eq_some_iff]
    simp only [h.1, h.2, true_and, decide_eq_true_eq]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun g => h ⟨g.1,g.2.1⟩

theorem billed {E lim b p menu a c r} (ok : Recovery.valid lim b)
    (h : attempt E lim b p menu a = some (c,r)) :
    Recovery.valid lim c ∧ c.spent = b.spent+1 ∧ c.used a.src = b.used a.src+1 ∧
    c.trials = b.trials+1 ∧ close E p menu a = r := by
  obtain ⟨d,hd,hpair⟩ := Option.map_eq_some_iff.mp h
  cases hpair
  obtain ⟨hs,ht,hu⟩ := charge hd
  exact ⟨cap hd ok,hs,by simpa using hu a.src,ht,rfl⟩

theorem witness {E p menu a t root} (h : close E p menu a = some t)
    (path : Recovery.Path E root p.session) :
    (∃ r, t.ticket = some r ∧ r.origin = root.initial ∧ r.sql = t.current ∧
       r.executor = E.executor ∧ r.snapshot = E.snapshot ∧
       (r.result = .rows ∨ r.result = .empty)) ∧
    output E t = t.current ∧
    t.ledger.history = p.session.ledger.history ∪ active p.session.ledger ∧
    (∀ x k, p.session.ledger.names x = some k → t.ledger.names x = some k) ∧
    ∀ x, (∀ op ∈ a.trial.offer.script, x ∉ slots op.writes) →
      image p.session.current x = image t.current x := by
  obtain ⟨_,_,pass,clean⟩ := exactClose.mp h
  obtain ⟨r,_,ticket,source,sql,exec,snap,code,out⟩ := published path pass clean
  have retire := Suite.Solution.all.integration.retirement _ _ _ _ _ pass
  rw [clean, Finset.sdiff_empty] at retire
  exact ⟨⟨r,ticket,source,sql,exec,snap,code⟩,out,retire,
         Suite.Solution.all.integration.locks _ _ _ _ _ pass,
         fun x hx => (Suite.Solution.all.integration.unchanged _ _ _ _ _ pass x hx).symm⟩

theorem noTicket {E p menu} {a : Input} (h : a.trial.proofOfRun = none) : close E p menu a = none := by
  cases hx : close E p menu a with
  | none => rfl
  | some t =>
    obtain ⟨_,_,pass,clean⟩ := exactClose.mp hx
    obtain ⟨r,hr,_⟩ := Suite.Solution.all.integration.receipt _ _ _ _ _ pass clean
    simp [h] at hr

#print axioms exactClose
#print axioms billed
#print axioms witness
#print axioms noTicket
end FinalRepair
