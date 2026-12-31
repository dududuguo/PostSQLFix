import Proofs
import Answer

set_option autoImplicit false

/- One frozen operation is an offer carrying a whole ordered plan. The set
   contains the offer, never a set of its atoms: repeated writes retain order. -/
namespace KernelRefinement
open AC AbstractAC PostSQLFix
open AbstractWork.Replay (bad bump)

variable {Q A F R L V : Type}
variable (i : Instance Q A F R L V) (menu : List A)
variable [DecidableEq Q] [DecidableEq A] [DecidableEq F]

def env : Env Q F A A where
  analyze q := (i.analyze q).map List.toFinset
  candidateOps _ := menu.toFinset
  enumerate _ _ a := [{a}]
  planCheck q t ops := menu.any fun a =>
    ops == {a} && t == i.job.target a && (services i).edit q a && i.paired q a

def spec : Spec Q F A F where
  obligation := fun q _ => i.valid q
  holds q f := ¬i.fault q f
  key _ f := f
  planRel q t ops := ∃ a, ops = {a} ∧ t = i.job.target a ∧
    PlanSpec.Legal i.contract q t (i.plan q a) ∧ (i.valid q → i.valid t → i.links q a)

theorem coverage (ha : AdapterLaws i) : A1 (env i menu) (spec i) := by
  intro q v f hv _ h
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact List.mem_toFinset.mpr ((ha.identity q xs f hx).mpr (not_not.mp h))

theorem localPlan (hr : RuleLaws i.contract i.checks) (ha : AdapterLaws i) :
    P2 (env i menu) (spec i) := by
  intro q t ops h
  have c := h.2.2
  simp only [env, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at c
  obtain ⟨a,_,⟨⟨⟨he,rfl⟩,good⟩,link⟩⟩ := c
  exact ⟨a, he, rfl, (AbstractWork.Run.edit_iff hr q a).mp good,
    fun v w => (ha.migration q a v w).mp link⟩

def project (p : Point Q F) (old : List F) : Cursor Q F :=
  ⟨⟨p.here,old.toFinset,p.retired.toFinset⟩,p.retries⟩

/-- The frozen gate has no source stamp or execution API. Only the extra
    preconditions are checked here. Failed analysis goes to the gate. -/
def ready (p : Point Q F) (old : List F) (a : A) :=
  i.current p a && match i.analyze (i.job.target a) with
  | some [] =>
      let t := i.job.target a
      i.job.text t != i.job.original && i.observed (install p t old []) (i.job.text t)
  | _ => true

def request (p : Point Q F) (old : List F) (a : A) : Reply Q A :=
  if ready i p old a then .candidate (i.job.target a) a else .invalid

def decision (p : Point Q F) (old : List F) (a : A) :=
  gate (env i menu) (project p old).state (request i p old a)

theorem card (xs : List F) : xs.toFinset.card = xs.eraseDups.length := by
  rw [← List.toFinset_card_of_nodup (AbstractWork.Lists.nodup_eraseDups xs)]
  congr 1
  ext
  simp

omit [DecidableEq Q] in
theorem project_install (p : Point Q F) (t : Q) (old next : List F) :
    project (install p t old next) next =
      ⟨⟨t,next.toFinset,p.retired.toFinset ∪ (old.toFinset \ next.toFinset)⟩,0⟩ := by
  have h : (install p t old next).retired.toFinset =
      p.retired.toFinset ∪ (old.toFinset \ next.toFinset) := by
    ext
    simp [install]
  simp [project, h, show (install p t old next).here = t from rfl,
    show (install p t old next).retries = 0 from rfl]

/-- Both directions matter. An analyzer or a submitter cannot force a
    refusal by discarding an otherwise legal proposal in the translation. -/
theorem gate_iff (p : Point Q F) (old : List F) (a : A) (mem : a ∈ menu)
    (ops : Finset A) (y : State Q F) :
    decision i menu p old a = .accept ops y ↔
      ∃ next, i.analyze (i.job.target a) = some next ∧
        ready i p old a = true ∧ bad (services i) p old.eraseDups next.eraseDups a = false ∧
        ops = {a} ∧ y = (project (install p (i.job.target a) old next) next).state := by
  have pass : Pass (env i menu) p.here (i.job.target a) {a} ↔
      (services i).edit p.here a = true ∧ i.paired p.here a = true := by
    simp [Pass, env, mem]
  constructor
  · intro h
    obtain ⟨t,b,w,req,hw,lt,dis,only,ok,eq⟩ := Proofs.gate_eq_accept (env i menu) h
    unfold request at req
    split at req
    · rename_i yes
      cases req
      obtain ⟨next, hn, rfl⟩ := Option.map_eq_some_iff.mp hw
      change ops ∈ [{a}] at only
      obtain rfl := List.mem_singleton.mp only
      refine ⟨next,hn,yes,(AbstractWork.Run.bad_false ..).mpr ⟨?_,?_,(pass.mp ok)⟩,rfl,?_⟩
      · simpa only [project, card] using lt
      · simpa [Finset.disjoint_left, project] using dis
      · rw [project_install]
        exact eq
    · contradiction
  · rintro ⟨next,hn,yes,good,rfl,rfl⟩
    obtain ⟨lt,dis,pair⟩ := (AbstractWork.Run.bad_false ..).mp good
    have he : (env i menu).analyze (i.job.target a) = some next.toFinset := by
      simp [env, hn]
    have hd : Disjoint next.toFinset p.retired.toFinset := by
      simpa [Finset.disjoint_left] using dis
    obtain ⟨ops,hops⟩ := Proofs.gate_accepts_of (env i menu) (s := (project p old).state)
      (h := a) he (by simpa only [project, card] using lt) hd
      ⟨{a}, List.mem_singleton_self _, pass.mpr pair⟩
    obtain ⟨_,_,_,eq,_,_,_,only,_⟩ := Proofs.gate_eq_accept (env i menu) hops
    cases eq
    obtain rfl := List.mem_singleton.mp (show ops ∈ [{a}] from only)
    rw [decision, request, if_pos yes, project_install]
    exact hops


/-- The two traces share the consumed offers, the clock, active faults and
    retired identities at *every* gate. No arbitrary rejection constructor. -/
inductive Paired : Point Q F → List F → List A → List (Event Q F A A) → Point Q F → Prop
  | done (p) : Paired p [] [] [] p
  | miss {p old used es last} (a : A) (why : Reason)
      (dirty : old ≠ []) (openNow : openBudget i p) (chosen : a ∈ menu)
      (gateResult : decision i menu p old a = .reject why)
      (rest : Paired (bump p) old used es last) :
      Paired p old (a :: used) (⟨request i p old a, .reject why⟩ :: es) last
  | hit {p old used es last} (a : A) (next : List F)
      (dirty : old ≠ []) (openNow : openBudget i p) (chosen : a ∈ menu)
      (report : i.analyze (i.job.target a) = some next)
      (gateResult : decision i menu p old a = .accept {a}
        (project (install p (i.job.target a) old next) next).state)
      (rest : Paired (install p (i.job.target a) old next) next used es last) :
      Paired p old (a :: used) (⟨request i p old a, .accept {a}
        (project (install p (i.job.target a) old next) next).state⟩ :: es) last

theorem execution {p old used es last} (path : Paired i menu p old used es last) :
    Execution (env i menu) i.job.k (project p old) es (project last []) ∧
    last.spent = p.spent + es.length ∧ used.length = es.length := by
  induction path with
  | done => exact ⟨.nil _,rfl,rfl⟩
  | @miss p old _ _ _ a why dirty op _ hg _ ih =>
    have en : Enabled i.job.k (project p old) :=
      ⟨fun h => dirty ((List.toFinset_eq_empty_iff old).mp h), op.1⟩
    refine ⟨.cons en ?_ ih.1, ?_, by simp [ih.2.2]⟩
    · unfold decision at hg
      simp only [PostSQLFix.advance,hg]
      rfl
    · simp [ih.2.1, bump, Nat.add_assoc, Nat.add_comm]
  | @hit p old _ _ _ a next dirty op _ _ hg _ ih =>
    have en : Enabled i.job.k (project p old) :=
      ⟨fun h => dirty ((List.toFinset_eq_empty_iff old).mp h), op.1⟩
    refine ⟨.cons en ?_ ih.1, ?_, by simp [ih.2.2]⟩
    · unfold decision at hg
      simp only [PostSQLFix.advance,hg]
      rfl
    · simp [ih.2.1, install, Nat.add_assoc, Nat.add_comm]

def advances (p : Point Q F) (old : List F) (a : A) (next : List F) :=
  ready i p old a = true ∧ bad (services i) p old.eraseDups next.eraseDups a = false

theorem paired_of_replay (xs : List A) (p : Point Q F) (old : List F) (sql : String)
    (subset : xs ⊆ menu) (dirty : old ≠ [])
    (h : AC.replay i.job (services i) p old.eraseDups xs = some sql) :
    ∃ used tail es last, xs = used ++ tail ∧ Paired i menu p old used es last ∧
      i.job.text last.here = sql ∧ i.analyze last.here = some [] ∧
      i.observed last sql = true ∧ last.spent ≤ i.job.limit := by
  induction xs generalizing p old with
  | nil => simp [AC.replay] at h
  | cons a rest ih =>
    by_cases stopNow : i.job.k ≤ p.retries ∨ i.job.limit ≤ p.spent
    · rw [AbstractWork.Replay.stop _ _ _ _ _ _ stopNow] at h
      contradiction
    have hk : p.retries < i.job.k := by omega
    have hl : p.spent < i.job.limit := by omega
    have op : openBudget i p := ⟨hk,hl⟩
    have mem : a ∈ menu := subset (by simp)
    have sub : rest ⊆ menu := fun _ hx => subset (by simp [hx])
    have refuse :
        (∀ next, i.analyze (i.job.target a) = some next → ¬ advances i p old a next) →
        AC.replay i.job (services i) p old.eraseDups (a :: rest) =
          AC.replay i.job (services i) (bump p) old.eraseDups rest →
        ∃ used tail es last, a :: rest = used ++ tail ∧ Paired i menu p old used es last ∧
          i.job.text last.here = sql ∧ i.analyze last.here = some [] ∧
          i.observed last sql = true ∧ last.spent ≤ i.job.limit := by
      intro no eq
      rw [eq] at h
      obtain ⟨used,tail,es,last,cut,path,out⟩ := ih _ _ sub dirty h
      cases hg : decision i menu p old a with
      | reject why =>
        exact ⟨a::used,tail,_,last,by simp [cut],.miss a why dirty op mem hg path,out⟩
      | accept ops y =>
        obtain ⟨next,hn,rd,ok,_⟩ := (gate_iff i menu p old a mem ops y).mp hg
        exact False.elim (no next hn ⟨rd,ok⟩)
    cases hc : i.current p a with
    | false =>
      exact refuse (by simp [advances, ready, hc])
        (AbstractWork.Replay.not_current _ _ _ _ _ _ hk hl hc)
    | true =>
      cases hn : i.analyze (i.job.target a) with
      | none =>
        exact refuse (by simp [hn]) (AbstractWork.Replay.no_report _ _ _ _ _ _ hk hl hc hn)
      | some next =>
        cases hb : bad (services i) p old.eraseDups next.eraseDups a with
        | true =>
          exact refuse (by rintro ys hy; rw [hn] at hy; cases hy; simp [advances,hb])
            (AbstractWork.Replay.rejected _ _ _ _ _ _ hk hl hc next hn hb)
        | false =>
          have hit := fun hr : ready i p old a = true =>
            (gate_iff i menu p old a mem {a}
              (project (install p (i.job.target a) old next) next).state).mpr
                ⟨next,hn,hr,hb,rfl,rfl⟩
          by_cases hz : next = []
          · subst next
            have eq := AbstractWork.Replay.finishes i.job (services i) p old.eraseDups a rest
              hk hl hc hn hb
            by_cases ok : (i.job.text (i.job.target a) != i.job.original &&
                i.observed (install p (i.job.target a) old []) (i.job.text (i.job.target a))) = true
            · erw [eq, if_pos ok] at h
              cases h
              exact ⟨[a],rest,_,_,rfl,.hit a [] dirty op mem hn
                (hit (by simpa [ready,hc,hn] using ok)) (.done _),rfl,hn,
                (Bool.and_eq_true _ _ |>.mp ok).2,hl⟩
            · exact refuse (by simp [advances,ready,hc,hn,ok]) (by erw [eq,if_neg ok])
          · rw [AbstractWork.Replay.continues _ _ _ _ _ _ hk hl hc next hn hb hz] at h
            obtain ⟨used,tail,es,last,cut,path,out⟩ :=
              ih (install p (i.job.target a) old next) next sub hz h
            have yes : ready i p old a = true := by
              cases next with
              | nil => contradiction
              | cons => simp [ready,hc,hn]
            exact ⟨a::used,tail,_,last,by simp [cut],.hit a _ dirty op mem hn (hit yes) path,out⟩


/-- A complete charged prefix, not a subsequence of successful edits.
    The kernel re-runs the replies from init, including all rejected ones. -/
def Refines (sql : String) : Prop :=
  ∃ old used tail es last,
    menu = used ++ tail ∧ i.analyze i.job.root = some old ∧ old ≠ [] ∧
    Paired i menu ⟨i.job.root,[],0,0,0⟩ old used es last ∧
    i.job.text last.here = sql ∧ i.observed last sql = true ∧
    let z : Result Q F A A := ⟨project last [], .clean, es⟩
    let start := init i.job.root old.toFinset
    let E := env i menu
    run E i.job.k i.job.root (script z) = some z ∧
    Trace E (spec i) i.job.k start es z.last ∧
    last.retired.toFinset = seen old.toFinset es ∧
    used.length = es.length ∧ es.length = last.spent ∧ last.spent ≤ i.job.limit ∧
    countAccept es ≤ old.toFinset.card ∧ es.length ≤ old.toFinset.card * i.job.k ∧
    (∀ f, ¬i.fault last.here f)

theorem simulate (hr : RuleLaws i.contract i.checks) (ha : AdapterLaws i)
    (safety : Runtime1 (env i menu) (spec i)) (halting : Runtime2 (env i menu))
    (sql : String) (out : monitor i.job (services i) menu = some sql) : Refines i menu sql := by
  cases hf : i.failed with
  | false => rw [AbstractWork.Run.monitor_failed menu hf] at out; contradiction
  | true =>
    cases hi : i.analyze i.job.root with
    | none => rw [AbstractWork.Run.monitor_noroot menu hi] at out; contradiction
    | some old =>
      by_cases hz : old = []
      · subst old
        rw [AbstractWork.Run.monitor_clean menu hi] at out
        contradiction
      rw [AbstractWork.Run.monitor_run menu old hf hi hz] at out
      obtain ⟨used,tail,es,last,split,path,text,hfin,receipt,limit⟩ :=
        paired_of_replay i menu menu _ old sql (fun _ h => h) hz out
      let z : Result Q F A A := ⟨project last [], .clean, es⟩
      let E := env i menu
      have hinit : E.analyze i.job.root = some old.toFinset := by simp [E,env,hi]
      obtain ⟨exec,clock,len⟩ := execution i menu path
      change Execution E i.job.k (init i.job.root old.toFinset) es z.last at exec
      have hrep : PostSQLFix.replay E i.job.k i.job.root z = true := by
        have log := Proofs.replayFrom_of_execution E exec
        unfold PostSQLFix.replay
        rw [hinit]
        change (match replayFrom E i.job.k (init i.job.root old.toFinset) es with
          | none => false
          | some c => decide (c = z.last) && decide (c.state.V.card = 0)) = true
        rw [log]
        simp [z,project]
      have ran := Proofs.Final.exactReplay_holds E _ _ _ hrep
      obtain ⟨z',ran',_,_,_,commits,bound⟩ := halting _ _ _ (script z) hinit
      rw [ran] at ran'
      cases ran'
      have p2 := localPlan i menu hr ha
      obtain ⟨_,preserves,hist,_⟩ := safety p2
      have wf : WF E (init i.job.root old.toFinset).state := ⟨hinit,by simp [init]⟩
      have trace := (preserves _ _ _ _ wf exec).1
      have ledger := (hist _ _ _ _ _ hinit trace).1
      have valid : i.valid last.here := (ha.domain _).mp ⟨[],hfin⟩
      have clean := Proofs.Final.k1b_holds E (spec i) _ _ _ _ _
        p2 (coverage i menu ha) hinit ran rfl
      exact ⟨old,used,tail,es,last,split,hi,hz,path,text,receipt,ran,trace,
        by simpa [z,project] using ledger,len, by simpa using clock.symm,limit,
        commits,bound,fun f => clean f valid⟩

end KernelRefinement
