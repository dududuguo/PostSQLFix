import PathCertificate
set_option autoImplicit false
namespace PostSQLFix.Repairability.Certificate
open AbstractAC

/- Link the offer stream to its actual audit. Local decisions are specified
   independently of the meter. A valid offer cannot be hidden by logging a
   rejection. The unconsumed suffix is irrelevant after the final receipt. -/
variable {I Q F R L V : Type} [DecidableEq F] (d : Domain I Q F R L V)

def accepted {A : Type} : List A → List Event → List A
  | p::ps, e::es => if e.accepted then p :: accepted ps es else accepted ps es
  | _, _ => []

def Decisions (past : List Q) (q : Q) :
    List (Offer I Q R) → List Event → String → Prop
  | p::ps, e::es, sql =>
    if e.accepted then Edge d past q p ∧
      ((Final d p.target ∧ sql = d.text p.target ∧ es = []) ∨
       (faults d p.target ≠ ∅ ∧ Decisions (q :: past) p.target ps es sql))
    else ¬(Edge d past q p ∧ (faults d p.target ≠ ∅ ∨ Final d p.target)) ∧
      Decisions past q ps es sql
  | _, _, _ => False

theorem decisions_path {past : List Q} {q : Q} {ps : List (Offer I Q R)} {es : List Event}
    {sql : String} (h : Decisions d past q ps es sql) :
    Path d past q (accepted ps es) sql ∧ es.length ≤ ps.length ∧
      (accepted ps es).length = (es.filter Event.accepted).length := by
  induction ps generalizing es past q with
  | nil => simp [Decisions] at h
  | cons p ps ih =>
    cases es with
    | nil => simp [Decisions] at h
    | cons e es =>
      simp only [Decisions] at h
      rw [accepted]
      split
      next yes =>
        rw [if_pos yes] at h
        rcases h with ⟨edge,⟨done,rfl,rfl⟩|⟨dirty,more⟩⟩
        · exact ⟨by simpa [accepted] using Path.last edge done,by simp,by simp [accepted,yes]⟩
        · obtain ⟨path,len,num⟩ := ih more
          exact ⟨Path.step edge dirty path,by simpa using len,by simp [num,yes]⟩
      next no =>
        rw [if_neg no] at h
        obtain ⟨path,len,num⟩ := ih h.2
        exact ⟨path,by simpa using len,by simp [num,no]⟩

variable [DecidableEq I] [DecidableEq Q] [DecidableEq R] (a : Adapter d)

private theorem charges (faith : Faithful d a) (s : AC.Prefix Q)
    (valid : d.supported s.here = true) (ps : List (Offer I Q R)) (sql : String) :
    AC.wins (machine d a).job (meaning (machine d a)) s ps sql ↔
      ∃ es n, Decisions d s.earlier s.here ps es sql ∧
        s.spent + es.length ≤ d.limit ∧ Paid d.k s.earlier.length s.retries es n := by
  induction ps generalizing s with
  | nil => simp [AC.wins,Decisions]
  | cons p ps ih =>
    rw [AbstractWork.Run.wins_cons,edge_iff d a faith s p valid,terminal_iff,clean_iff]
    constructor
    · rintro ⟨hk,cap,⟨edge,done,rfl⟩|⟨edge,dirty,more⟩|⟨no,rest⟩⟩
      · exact ⟨[⟨s.earlier.length,s.retries+1,true⟩],_,⟨edge,Or.inl ⟨done,rfl,rfl⟩⟩,cap,
          .accept hk (.done _)⟩
      · obtain ⟨es,n,log,len,paid⟩ := (ih (AC.takeStep s p.target) edge.2.1).mp more
        refine ⟨⟨s.earlier.length,s.retries+1,true⟩ :: es,n,
          ⟨edge,Or.inr ⟨dirty,log⟩⟩,?_,.accept hk paid⟩
        change s.spent+1+es.length ≤ d.limit at len
        rw [List.length_cons]; omega
      · obtain ⟨es,n,log,len,paid⟩ := (ih (AC.miss s) valid).mp rest
        refine ⟨⟨s.earlier.length,s.retries+1,false⟩ :: es,n,⟨no,log⟩,?_,.reject hk paid⟩
        change s.spent+1+es.length ≤ d.limit at len
        rw [List.length_cons]; omega
    · rintro ⟨es,n,log,len,paid⟩
      cases es with
      | nil => simp [Decisions] at log
      | cons e es =>
        rw [List.length_cons] at len
        have cap : s.spent < d.limit := by omega
        have cap' : s.spent + 1 + es.length ≤ d.limit := by omega
        generalize hi : s.retries = r at paid
        cases paid with
        | reject hk tail =>
          subst r
          simp only [Decisions,Bool.false_eq_true,if_false] at log
          exact ⟨hk,cap,Or.inr (Or.inr ⟨log.1,(ih (AC.miss s) valid).mpr ⟨_,_,log.2,cap',tail⟩⟩)⟩
        | accept hk tail =>
          subst r
          simp only [Decisions,if_true] at log
          refine ⟨hk,cap,?_⟩
          rcases log with ⟨edge,⟨done,hsql,_⟩|⟨dirty,more⟩⟩
          · exact Or.inl ⟨edge,done,hsql⟩
          · exact Or.inr (Or.inl ⟨edge,dirty,
              (ih (AC.takeStep s p.target) edge.2.1).mpr ⟨_,_,more,cap',tail⟩⟩)

def Checked (ps : List (Offer I Q R)) (es : List Event) (sql : String) :=
  Decisions d [] d.root ps es sql ∧ audited d.k d.limit (accepted ps es).length es = true

theorem audit_exact (faith : Faithful d a) (ps : List (Offer I Q R)) (sql : String) :
    run d a ps = some sql ↔ Entry d ∧ ∃ es, Checked d ps es sql := by
  rw [show run d a ps = some sql ↔ _ from
    AbstractWork.Run.exact (i := machine d a) faith.rules (adapter d a faith) ps sql]
  unfold AC.Accept
  rw [clean_iff]
  constructor
  · rintro ⟨bad,ok,dirty,win⟩
    obtain ⟨es,n,ds,len,paid⟩ := (charges d a faith ⟨[],d.root,0,0⟩ ok ps sql).mp win
    obtain ⟨path,_,ncommits⟩ := decisions_path d ds
    refine ⟨⟨bad,ok,dirty⟩,es,ds,(audited_exact ..).mpr ⟨(path_bound d path).1,?_,?_⟩⟩
    · simpa using len
    · have count : (accepted ps es).length = n := by
        simpa [← ncommits] using count_length paid
      rw [count]; exact paid
  · rintro ⟨⟨bad,ok,dirty⟩,es,ds,meter⟩
    obtain ⟨_,bound,paid⟩ := (audited_exact ..).mp meter
    exact ⟨bad,ok,dirty,(charges d a faith ⟨[],d.root,0,0⟩ ok ps sql).mpr
      ⟨es,_,ds,by simpa using bound,paid⟩⟩

omit [DecidableEq I] [DecidableEq Q] [DecidableEq R] in
theorem checked_path {ps : List (Offer I Q R)} {es : List Event} {sql : String}
    (c : Checked d ps es sql) :
    Path d [] d.root (accepted ps es) sql ∧
    (inspect ∅ (faults d d.root) ((accepted ps es).map fun x => faults d x.target)).isSome = true ∧
    (accepted ps es).length ≤ es.length ∧ es.length ≤ ps.length ∧ es.length ≤ d.limit := by
  obtain ⟨path,len,number⟩ := decisions_path d c.1
  exact ⟨path,path_passes d path,by rw [number]; exact List.length_filter_le _ _,
    len,((audited_exact ..).mp c.2).2.1⟩

theorem full_loop (g : Search d) (faith : Faithful d a) (ha : Adequate d g) (sql : String) :
    (sql ∈ outputs d a g ↔ Repairable d sql) ∧
    (Repairable d sql ↔ ∃ ps, run d a ps = some sql) ∧
    (Repairable d sql ↔ Entry d ∧ ∃ ps es, Checked d ps es sql) := by
  obtain ⟨plans,monitor⟩ := closed_loop d a g faith ha sql
  refine ⟨plans,monitor,monitor.trans ?_⟩
  constructor
  · rintro ⟨ps,h⟩
    obtain ⟨e,es,record⟩ := (audit_exact d a faith ps sql).mp h
    exact ⟨e,ps,es,record⟩
  · rintro ⟨e,ps,es,record⟩
    exact ⟨ps,(audit_exact d a faith ps sql).mpr ⟨e,es,record⟩⟩

#check decisions_path
#check audit_exact
#check checked_path
#check full_loop
#print axioms decisions_path
#print axioms audit_exact
#print axioms checked_path
#print axioms full_loop

/-- The input-level question. A complete reference search can decide it.
    A single exhausted stream is not such a search. -/
theorem can_repair (g : Search d) (faith : Faithful d a) (ha : Adequate d g) :
    (CanRepair d ↔ (outputs d a g).Nonempty) ∧
    (CanRepair d ↔ ∃ ps sql, run d a ps = some sql) ∧
    (CanRepair d ↔ Entry d ∧ ∃ ps es sql, Checked d ps es sql) := by
  constructor
  · exact ⟨fun ⟨sql,h⟩ => ⟨sql,((full_loop d a g faith ha sql).1).mpr h⟩,
      fun ⟨sql,h⟩ => ⟨sql,((full_loop d a g faith ha sql).1).mp h⟩⟩
  constructor
  · constructor
    · rintro ⟨sql,h⟩
      obtain ⟨ps,w⟩ := (repairable_iff d a faith sql).mp h
      exact ⟨ps,sql,w⟩
    · rintro ⟨ps,sql,w⟩
      exact (sound d a faith w).2.1
  · constructor
    · rintro ⟨sql,h⟩
      obtain ⟨entry,ps,es,ok⟩ := (full_loop d a g faith ha sql).2.2.mp h
      exact ⟨entry,ps,es,sql,ok⟩
    · rintro ⟨entry,ps,es,sql,ok⟩
      exact ⟨sql,(full_loop d a g faith ha sql).2.2.mpr ⟨entry,ps,es,ok⟩⟩

#check can_repair
#print axioms can_repair

end PostSQLFix.Repairability.Certificate
