/-!
Column repairs recovered from a rejected draft, in any query block, and the
one slot of the per-state budget in which they are proposed. Reading inner
blocks, older drafts and the last slot are optional in the program. The rule
for ON equalities always applies.

The adapter resolves blocks, sources, catalog names and AST addresses. It
reports for each qualified column its block, its text in the committed SQL and
the column found at the same address of the draft. A draft supplies values for
diagnosed references only. All other text comes from the committed SQL.

Outside this model: SQL parsing, the diagnoses themselves, grouping and
aggregation, engine execution, and whether a column answers the question. Every
proposal still passes the frame check, the monitor and the engine.
-/
set_option autoImplicit false
namespace DraftBindings

abbrev Ref := String × String
abbrev Key := Nat × Ref

/-- `none` is a source whose output columns are not known, such as `SELECT *`. -/
structure Role where
  name : String
  cols : Option (List String)
  /-- A base table. Only these are diagnosed with other owners of the name. -/
  base : Bool := true
  deriving Repr, DecidableEq

structure Block where
  roles : List Role
  /-- The draft has the same sources in the same order in this block. -/
  aligned : Bool := true
  deriving Repr, DecidableEq

inductive Slot where
  | plain
  /-- A projection without an alias in an inner block. Its spelling is an export. -/
  | exposed
  /-- One side of an equality in ON, the other side in the committed SQL and in
  the draft, and the join prefix. -/
  | join (peer : Ref) (said : Option Ref) (visible : List String) (introduced : String)
  deriving Repr, DecidableEq

structure Use where
  block : Nat
  src : Ref
  draft : Option Ref
  slot : Slot := .plain
  deriving Repr, DecidableEq

def Use.key (u : Use) : Key := (u.block, u.src)

/-- A diagnosis allows a new column, or for a missing alias a new qualifier only.
Nonempty owners hold the same column name and restrict a change of role. -/
inductive Grant where
  | rebind (owners : List String)
  | qualify
  deriving Repr, DecidableEq

structure Query where
  blocks : List Block
  grants : List (Key × Grant)
  uses : List Use
  deriving Repr

def Query.roles (q : Query) (i : Nat) : List Role := (q.blocks[i]?.map Block.roles).getD []

def known (rs : List Role) (r : String) : Bool :=
  rs.any fun x => x.name == r && x.cols.isSome

def owns (rs : List Role) (c : Ref) : Bool :=
  rs.any fun x => x.name == c.1 && (x.cols.getD []).contains c.2

def permits (rs : List Role) (g : Grant) (src dest : Ref) : Bool :=
  match g with
  | .rebind [] => known rs src.1 && !owns rs src
  | .rebind (o::os) => known rs src.1 && !owns rs src && (o::os).contains dest.1 && src.2 == dest.2
  | .qualify => !(rs.any fun x => x.name == src.1) && src.2 == dest.2

/-- The other endpoint is a dependency, and the draft must have the same one.
Otherwise the result is an equality that neither statement contains. A visible
role stays on its side. -/
def linked (src dest : Ref) : Slot → Bool
  | .plain => true
  | .exposed => false
  | .join peer said visible introduced =>
      said == some peer && dest.1 != peer.1 && visible.contains dest.1 && visible.contains peer.1 &&
      (introduced == dest.1 || introduced == peer.1) &&
      (!visible.contains src.1 || src.1 == dest.1)

def Query.usesOf (q : Query) (k : Key) : List Use := q.uses.filter fun u => u.key == k

def Query.target (q : Query) (k : Key) : Option Ref := (q.usesOf k).head?.bind Use.draft

structure Edit where
  key : Key
  dest : Ref
  weight : Nat
  reads : List Key
  deriving Repr, DecidableEq

def Use.reads (u : Use) : List Key :=
  match u.slot with
  | .join peer _ _ _ => [(u.block, peer)]
  | _ => []

def admits (q : Query) (k : Key) (g : Grant) (d : Ref) : Bool :=
  (q.blocks[k.1]?.map Block.aligned).getD false && d != k.2 && owns (q.roles k.1) d &&
  permits (q.roles k.1) g k.2 d &&
  (q.usesOf k).all fun u => u.draft == some d && linked k.2 d u.slot

def propose (q : Query) (k : Key) (g : Grant) : Option Edit :=
  match q.target k with
  | none => none
  | some d => if admits q k g d then
      some ⟨k, d, (q.usesOf k).length, (q.usesOf k).flatMap Use.reads⟩ else none

def menu (q : Query) : List Edit := q.grants.filterMap fun (k,g) => propose q k g

/-- An edit may not change a value on which another selected edit relies. -/
def compatible (es : List Edit) : Bool :=
  es.all fun e => es.all fun f => !e.reads.contains f.key

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => let r := subsets xs; r.map (x :: ·) ++ r

def total (es : List Edit) : Nat := (es.map Edit.weight).sum

/-- All edits together, or the only heaviest compatible part. A tie abstains. -/
def choose (es : List Edit) : Option (List Edit) :=
  if es.isEmpty then none else if compatible es then some es else
  let parts := (subsets es).filter fun s => !s.isEmpty && compatible s
  let top := parts.foldl (fun n s => max n (total s)) 0
  match parts.filter fun s => total s == top with
  | [s] => some s
  | _ => none

def extract (q : Query) : Option (List Edit) := choose (menu q)

def apply (es : List Edit) (u : Use) : Ref :=
  ((es.find? fun e => e.key == u.key).map Edit.dest).getD u.src

/-! ## What an extracted edit guarantees -/

theorem mem_subsets {α : Type} {s : List α} : ∀ {xs : List α}, s ∈ subsets xs → ∀ x ∈ s, x ∈ xs
  | [], h, x, hx => by simp [subsets] at h; simp [h] at hx
  | y::ys, h, x, hx => by
    simp only [subsets, List.mem_append, List.mem_map] at h
    rcases h with ⟨r, hr, rfl⟩ | h
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (mem_subsets hr x hx)
    · exact List.mem_cons_of_mem _ (mem_subsets h x hx)

theorem choose_sound {es s : List Edit} (h : choose es = some s) :
    s ≠ [] ∧ compatible s = true ∧ ∀ e ∈ s, e ∈ es := by
  unfold choose at h
  split at h
  · contradiction
  · rename_i nonempty
    split at h
    · rename_i ok
      cases h
      exact ⟨by simpa using nonempty, ok, fun _ he => he⟩
    · simp only at h
      split at h
      · rename_i t only
        cases h
        have m : s ∈ ((subsets es).filter fun s => !s.isEmpty && compatible s) := by
          have : s ∈ [s] := by simp
          rw [← only] at this
          exact (List.mem_filter.mp this).1
        obtain ⟨sub, ok⟩ := List.mem_filter.mp m
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
        exact ⟨ok.1, ok.2, mem_subsets sub⟩
      · contradiction

theorem menu_sound {q : Query} {e : Edit} (h : e ∈ menu q) :
    ∃ g, (e.key,g) ∈ q.grants ∧ admits q e.key g e.dest = true ∧
      e.reads = (q.usesOf e.key).flatMap Use.reads := by
  simp only [menu, List.mem_filterMap] at h
  obtain ⟨⟨k,g⟩, mem, eq⟩ := h
  unfold propose at eq
  split at eq
  · contradiction
  · split at eq
    · rename_i ok
      cases eq
      exact ⟨g, mem, ok, rfl⟩
    · contradiction

/-- Each edit is diagnosed, in an aligned block, resolves an unresolved name to
a known local column, and has the same draft value at every use. -/
theorem extract_sound {q : Query} {s : List Edit} (h : extract q = some s) {e : Edit} (he : e ∈ s) :
    ∃ g, (e.key,g) ∈ q.grants ∧ owns (q.roles e.key.1) e.dest = true ∧
      permits (q.roles e.key.1) g e.key.2 e.dest = true ∧
      ∀ u ∈ q.uses, u.key = e.key → u.draft = some e.dest ∧ linked e.key.2 e.dest u.slot = true := by
  obtain ⟨g, mem, ok, _⟩ := menu_sound ((choose_sound h).2.2 e he)
  simp only [admits, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
  refine ⟨g, mem, ok.1.1.2, ok.1.2, ?_⟩
  intro u hu key
  exact ok.2 u (by simp [Query.usesOf, hu, key])

/-- A reference that already resolves is never replaced. -/
theorem keeps_bound {q : Query} {s : List Edit} (h : extract q = some s) {e : Edit} (he : e ∈ s) :
    owns (q.roles e.key.1) e.key.2 = false := by
  obtain ⟨g, _, _, p, _⟩ := extract_sound h he
  unfold permits at p
  split at p
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at p; exact p.2
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at p; exact p.1.1.2
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at p
    simp only [owns, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    intro x hx eq
    exact absurd eq (p.1 x hx)

theorem locality (es : List Edit) (u : Use) (h : ∀ e ∈ es, e.key ≠ u.key) : apply es u = u.src := by
  have : es.find? (fun e => e.key == u.key) = none := by
    simp only [List.find?_eq_none, beq_iff_eq]
    exact h
  simp [apply, this]

/-- A replacement never crosses into another block with the same spelling. -/
theorem other_block (es : List Edit) (u : Use) (h : ∀ e ∈ es, e.key.1 ≠ u.block) :
    apply es u = u.src :=
  locality es u fun e he eq => h e he (by rw [eq]; rfl)

theorem uniform (es : List Edit) (u v : Use) (h : u.key = v.key) : apply es u = apply es v := by
  have src : u.src = v.src := congrArg Prod.snd h
  simp [apply, h, src]

/-- An inner output name never changes. -/
theorem keeps_exports {q : Query} {s : List Edit} (h : extract q = some s) {u : Use}
    (hu : u ∈ q.uses) (ex : u.slot = .exposed) : apply s u = u.src := by
  apply locality
  intro e he eq
  obtain ⟨_, _, _, _, all⟩ := extract_sound h he
  have := (all u hu eq.symm).2
  simp [ex, linked] at this

/-- A changed ON equality is the one in the draft, keeps its opposite side, joins two visible roles and
still involves the table introduced by that JOIN. -/
theorem keeps_link {q : Query} {s : List Edit} (h : extract q = some s) {u : Use} (hu : u ∈ q.uses)
    {peer : Ref} {said : Option Ref} {vis : List String} {new : String}
    (sl : u.slot = .join peer said vis new)
    {e : Edit} (he : e ∈ s) (k : e.key = u.key) :
    (∀ v : Use, v.key = (u.block, peer) → apply s v = peer) ∧
    (u.draft, said) = (some e.dest, some peer) ∧
    e.dest.1 ≠ peer.1 ∧ e.dest.1 ∈ vis ∧ peer.1 ∈ vis ∧ (new = e.dest.1 ∨ new = peer.1) ∧
    (u.src.1 ∈ vis → u.src.1 = e.dest.1) := by
  obtain ⟨_, _, _, _, all⟩ := extract_sound h he
  obtain ⟨dr, l⟩ := all u hu k.symm
  have src : e.key.2 = u.src := by rw [k]; rfl
  simp only [sl, linked, src, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem,
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at l
  refine ⟨?_, by rw [dr, l.1.1.1.1.1], l.1.1.1.1.2, l.1.1.1.2, l.1.1.2, l.1.2, ?_⟩
  · intro v hv
    have c := (choose_sound h).2.1
    obtain ⟨_, _, _, reads⟩ := menu_sound ((choose_sound h).2.2 e he)
    have r : (u.block, peer) ∈ e.reads := by
      rw [reads]
      refine List.mem_flatMap.mpr ⟨u, by simp [Query.usesOf, hu, k], ?_⟩
      simp [Use.reads, sl]
    have : apply s v = v.src := by
      apply locality
      intro f hf eq
      simp only [compatible, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at c
      exact c e he f hf (by rw [eq, hv]; exact r)
    rw [this]
    exact congrArg Prod.snd hv
  · intro m
    rcases l.2 with no | eq
    · exact absurd m no
    · exact eq

/-! ## Progress of the binding part -/

def unresolved (q : Query) (es : List Edit) : List Use :=
  q.uses.filter fun u => !owns (q.roles u.block) (apply es u)

theorem apply_cases (es : List Edit) (u : Use) :
    (∃ e ∈ es, e.key = u.key ∧ apply es u = e.dest) ∨ apply es u = u.src := by
  unfold apply
  cases f : es.find? (fun e => e.key == u.key) with
  | none => right; simp
  | some e =>
    left
    exact ⟨e, List.mem_of_find?_eq_some f, by simpa using List.find?_some f, by simp⟩

/-- No use becomes unresolved. -/
theorem no_new {q : Query} {s : List Edit} (h : extract q = some s) :
    ∀ u ∈ unresolved q s, u ∈ unresolved q [] := by
  intro u hu
  obtain ⟨mem, bad⟩ := List.mem_filter.mp hu
  refine List.mem_filter.mpr ⟨mem, ?_⟩
  have base : apply [] u = u.src := locality [] u (by simp)
  rw [base]
  rcases apply_cases s u with ⟨e, he, k, eq⟩ | eq
  · obtain ⟨_, _, own, _, _⟩ := extract_sound h he
    have b : e.key.1 = u.block := by rw [k]; rfl
    rw [b] at own
    simp [eq, own] at bad
  · rwa [eq] at bad

theorem target_used {q : Query} {e : Edit} (h : e ∈ menu q) : ∃ u ∈ q.uses, u.key = e.key := by
  simp only [menu, List.mem_filterMap] at h
  obtain ⟨⟨k,g⟩, _, eq⟩ := h
  unfold propose at eq
  split at eq
  · contradiction
  · rename_i d t
    split at eq
    · cases eq
      simp only [Query.target, Option.bind_eq_some_iff] at t
      obtain ⟨u, hu, _⟩ := t
      have := List.mem_of_head? hu
      simp only [Query.usesOf, List.mem_filter, beq_iff_eq] at this
      exact ⟨u, this⟩
    · contradiction

theorem filter_lt {α : Type} (p r : α → Bool) : ∀ (xs : List α),
    (∀ x ∈ xs, p x = true → r x = true) → (∃ x ∈ xs, r x = true ∧ p x = false) →
    (xs.filter p).length < (xs.filter r).length
  | [], _, ⟨_, h, _⟩ => by simp at h
  | y::ys, sub, ⟨x, hx, rx, px⟩ => by
    have le : (ys.filter p).length ≤ (ys.filter r).length := by
      have : ∀ zs : List α, (∀ z ∈ zs, p z = true → r z = true) →
          (zs.filter p).length ≤ (zs.filter r).length := by
        intro zs
        induction zs with
        | nil => simp
        | cons z zs ih =>
          intro H
          have t := ih fun w hw => H w (List.mem_cons_of_mem _ hw)
          have hz := H z (by simp)
          cases pz : p z <;> cases rz : r z <;> simp_all <;> omega
      exact this ys fun z hz => sub z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [rx, px]; omega
    · have t := filter_lt p r ys (fun z hz => sub z (List.mem_cons_of_mem _ hz)) ⟨x, hx, rx, px⟩
      have hy := sub y (by simp)
      cases py : p y <;> cases ry : r y <;> simp_all <;> omega

/-- Every extraction strictly reduces the unresolved column uses. -/
theorem progress {q : Query} {s : List Edit} (h : extract q = some s) :
    (unresolved q s).length < (unresolved q []).length := by
  obtain ⟨ne, _, sub⟩ := choose_sound h
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil s ne
  obtain ⟨u, hu, k⟩ := target_used (sub e he)
  apply filter_lt
  · intro x hx bad
    exact (List.mem_filter.mp (no_new h x (List.mem_filter.mpr ⟨hx, bad⟩))).2
  · refine ⟨u, hu, ?_, ?_⟩
    · have base : apply [] u = u.src := locality [] u (by simp)
      have b := keeps_bound h he
      have k1 : e.key.1 = u.block := by rw [← k]; rfl
      have k2 : e.key.2 = u.src := by rw [← k]; rfl
      rw [k1, k2] at b
      simp [base, b]
    · rcases apply_cases s u with ⟨f, hf, fk, eq⟩ | eq
      · obtain ⟨_, _, own, _, _⟩ := extract_sound h hf
        have b : f.key.1 = u.block := by rw [fk]; rfl
        rw [b] at own
        simp [eq, own]
      · exfalso
        have some' : (s.find? fun f => f.key == u.key).isSome := by
          rw [List.find?_isSome]; exact ⟨e, he, by simp [k]⟩
        obtain ⟨f, ff⟩ := Option.isSome_iff_exists.mp some'
        have fm := List.mem_of_find?_eq_some ff
        have fk : f.key = u.key := by simpa using List.find?_some ff
        have ad : apply s u = f.dest := by simp [apply, ff]
        obtain ⟨_, _, own, _, _⟩ := extract_sound h fm
        have b := keeps_bound h fm
        have k2 : f.key.2 = u.src := by rw [fk]; rfl
        rw [k2, ← eq, ad, own] at b
        contradiction

/-! ## The last slot of one committed state

`r` is a rejected draft with nothing to recover, `p` a rejected draft with a
recoverable edit, `n` no SQL, `a` an accepted model reply. `g` declines. -/

inductive Reply where | r | p | n | a | g
  deriving Repr, DecidableEq

/-- `m` and `M` are a rejected and an accepted model reply, `s` and `S` the
recovered edit. -/
abbrev Trace := List Char

/-- Current rule: only the final draft counts after a decline. With `late`,
every draft of the state does. -/
def usable (late : Bool) (ds : List Reply) : Bool :=
  if late then ds.contains .p else ds.getLast? == some .p

/-- One state. `fuel` is the unused budget, `ds` the drafts so far. With
`late` the last slot goes to a recovered edit whenever a draft holds one. -/
def run (late ok : Bool) : Nat → List Reply → List Reply → Trace
  | 0, _, _ => []
  | fuel+1, ds, script =>
    if late && fuel == 0 && usable late ds then [if ok then 'S' else 's'] else
    match script with
    | [] => 'm' :: stop fuel ds
    | .a::_ => ['M']
    | .g::_ => 'm' :: stop fuel ds
    | .n::rest => 'm' :: run late ok fuel ds rest
    | x::rest => 'm' :: run late ok fuel (ds ++ [x]) rest
where
  /-- The fallback after a decline. -/
  stop (fuel : Nat) (ds : List Reply) : Trace :=
    if fuel != 0 && usable late ds then [if ok then 'S' else 's'] else []

theorem budget (late ok : Bool) : ∀ (k : Nat) (ds script : List Reply),
    (run late ok k ds script).length ≤ k
  | 0, _, _ => by simp [run]
  | k+1, ds, script => by
    unfold run
    split
    · simp
    · split
      · simp only [run.stop]; split <;> cases k <;> simp_all
      · simp
      · simp only [run.stop]; split <;> cases k <;> simp_all
      · simpa using budget late ok k _ _
      · simpa using budget late ok k _ _

theorem usable_none {late : Bool} {ds : List Reply} (h : Reply.p ∉ ds) : usable late ds = false := by
  cases late
  · simp only [usable, Bool.false_eq_true, if_false, beq_eq_false_iff_ne, ne_eq]
    exact fun e => h (List.mem_of_getLast? e)
  · simpa [usable] using h

/-- Without a recoverable draft both schedules are the same. -/
theorem unchanged (ok : Bool) : ∀ (k : Nat) (ds script : List Reply),
    Reply.p ∉ ds → Reply.p ∉ script → run true ok k ds script = run false ok k ds script
  | 0, _, _, _, _ => by simp [run]
  | k+1, ds, [], h, _ => by simp [run, run.stop, usable_none h]
  | k+1, ds, x::rest, h, hp => by
    have hr : Reply.p ∉ rest := fun e => hp (by simp [e])
    have hs : x ≠ .p → Reply.p ∉ ds ++ [x] := by
      intro hx m
      rcases List.mem_append.mp m with m | m
      · exact h m
      · exact hx (List.mem_singleton.mp m).symm
    cases x with
    | p => exact absurd (by simp) hp
    | r => simp [run, usable_none h]; exact unchanged ok k _ rest (hs (by decide)) hr
    | n => simp [run, usable_none h]; exact unchanged ok k _ rest h hr
    | a => simp [run, usable_none h]
    | g => simp [run, run.stop, usable_none h]

def isModel (c : Char) : Bool := c == 'm' || c == 'M'

/-- The model gets the same turns, except that the last one may be missing. -/
theorem model_prefix (ok : Bool) : ∀ (k : Nat) (ds script : List Reply),
    (run true ok k ds script).filter isModel <+: (run false ok k ds script).filter isModel
  | 0, _, _ => by simp [run]
  | k+1, ds, script => by
    have stops : ∀ late, (run.stop late ok k ds).filter isModel = [] := by
      intro late; unfold run.stop; cases ok <;> split <;> simp [isModel]
    by_cases last : (true && k == 0 && usable true ds) = true
    · unfold run
      rw [if_pos last]
      cases ok <;> simp [isModel]
    · have go := fun ds rest => model_prefix ok k ds rest
      replace last : ¬(k = 0 ∧ usable true ds = true) := by
        intro h; apply last; simp [h.1, h.2]
      cases script with
      | nil => simp [run, last, stops, isModel]
      | cons x rest => cases x <;> simp [run, last, stops, isModel, go]

/-- The most recent draft with a recoverable edit. Drafts are never combined. -/
def latest {α β : Type} (f : α → Option β) (ds : List α) : Option β := ds.reverse.findSome? f

theorem latest_sound {α β : Type} {f : α → Option β} {ds : List α} {b : β}
    (h : latest f ds = some b) : ∃ d ∈ ds, f d = some b := by
  obtain ⟨d, hd, eq⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨d, List.mem_reverse.mp hd, eq⟩

theorem latest_newest {α β : Type} (f : α → Option β) (ds : List α) (d : α) (b : β)
    (h : f d = some b) : latest f (ds ++ [d]) = some b := by
  simp [latest, h]

/-! ## Tables

t(id,a,b) is x, u(id,c,k) is y. The names bad and wrong exist nowhere. -/

inductive Piece where
  | text (source draft : String)
  | site (i : Nat) (src : Ref) (draft : Option Ref) (slot : Slot)

def lit (s : String) := Piece.text s s
def show' (r : Ref) := r.1 ++ "." ++ r.2

def tx : Role := ⟨"x", some ["id","a","b"], true⟩
def uy : Role := ⟨"y", some ["id","c","k"], true⟩
def pp : Role := ⟨"p", some ["v","w"], false⟩
def star : Role := ⟨"p", none, false⟩

def pool : List (Option Ref) :=
  [some ("x","a"), some ("x","b"), some ("y","c"), some ("x","none"), some ("x","bad"), none]

structure Case where
  label : String
  blocks : List Block
  pieces : List Piece

def pick (src : Ref) (d : Option Ref) : Option Ref := if d == some ("x","bad") then some src else d

/-- SELECT s1 [AS v] FROM t x JOIN u y ON s2 = y.id WHERE s3 > 0 -/
def body (i : Nat) (alias inner : Bool) (s1 s2 s3 : Ref) (d1 d2 d3 : Option Ref) : List Piece :=
  [lit "SELECT ", .site i s1 (pick s1 d1) (if inner && !alias then .exposed else .plain),
   lit ((if alias then " AS v" else "") ++ " FROM t x JOIN u y ON "),
   .site i s2 (pick s2 d2) (.join ("y","id") (some ("y","id")) ["x","y"] "y"), lit " = y.id WHERE ",
   .site i s3 (pick s3 d3) .plain, .text " > 0" " > 9"]

def shapes : List (String × Ref × Ref × Ref) :=
  [("same", ("x","bad"), ("x","bad"), ("x","bad")),
   ("two", ("x","bad"), ("x","wrong"), ("x","a")),
   ("where", ("x","a"), ("x","id"), ("x","bad"))]

def xy : Block := ⟨[tx,uy], true⟩

def frames : List (String × (Bool → Ref → Ref → Ref → Option Ref → Option Ref → Option Ref → List Block × List Piece)) :=
  [("single", fun al a b c d e f => ([xy], body 0 al false a b c d e f)),
   ("cte", fun al a b c d e f => ([xy, ⟨[pp], true⟩],
      [lit "WITH p AS ("] ++ body 0 al true a b c d e f ++ [lit ") SELECT COUNT(*) AS n FROM p"])),
   ("derived", fun al a b c d e f => ([xy, ⟨[pp], true⟩],
      [lit "SELECT COUNT(*) AS n FROM ("] ++ body 0 al true a b c d e f ++ [lit ") p"])),
   ("exists", fun al a b c d e f => ([xy, ⟨[⟨"z", some ["id","c","k"], true⟩], true⟩],
      [lit "SELECT z.id FROM u z WHERE EXISTS ("] ++ body 0 al true a b c d e f ++ [lit ")"])),
   ("main", fun al a b c d e f => ([⟨[tx], true⟩, xy],
      [lit "WITH p AS (SELECT x.id AS v FROM t x WHERE x.a > 0) "] ++ body 1 al false a b c d e f))]

/-- One name, unresolved in two blocks. Each block follows its own draft. -/
def twice (d e : Option Ref) : List Block × List Piece :=
  ([⟨[tx], true⟩, ⟨[⟨"x", some ["v"], false⟩, uy], true⟩],
   [lit "WITH p AS (SELECT ", .site 0 ("x","bad") (pick ("x","bad") d) .plain,
    lit " AS v FROM t x) SELECT ", .site 1 ("x","bad") (pick ("x","bad") e) .plain,
    lit " AS v FROM p x JOIN u y ON x.v = y.id"])

/-- Both sides of one equality are unresolved. Neither may rely on the other. -/
def both (d e : Option Ref) : List Block × List Piece :=
  ([xy, ⟨[pp], true⟩],
   [lit "WITH p AS (SELECT x.a AS v FROM t x JOIN u y ON ",
    .site 0 ("x","bad") (pick ("x","bad") d) (.join ("y","wrong") e ["x","y"] "y"), lit " = ",
    .site 0 ("y","wrong") e (.join ("x","bad") (pick ("x","bad") d) ["x","y"] "y"), lit ") SELECT COUNT(*) AS n FROM p"])

/-- The draft may join on another column of the opposite table. -/
def peers : List Case :=
  [some ("x","a"), some ("x","b"), some ("x","bad"), some ("y","c"), none].flatMap fun d =>
  [some ("y","id"), some ("y","k"), some ("y","none"), some ("x","id"), none].flatMap fun e =>
    let site := Piece.site 0 ("x","bad") d (.join ("y","id") e ["x","y"] "y")
    let other := Piece.text "y.id" ((e.map show').getD "1")
    [⟨"peer", [xy], [lit "SELECT x.a AS v FROM t x JOIN u y ON ", site, lit " = ", other, .text " WHERE x.a > 0" " WHERE x.a > 9"]⟩,
     ⟨"peer", [xy, ⟨[pp], true⟩], [lit "WITH p AS (SELECT x.a AS v FROM t x JOIN u y ON ", other, lit " = ", site,
       lit ") SELECT COUNT(*) AS n FROM p"]⟩]

/-- A source with unknown outputs, a missing alias, and another owner of the name. -/
def special : List Case :=
  let pq : List (Option Ref) := [some ("p","v"), some ("y","c"), some ("y","k"), some ("x","a"), some ("p","bad"), none]
  pq.flatMap fun d => [
   ⟨"star", [⟨[tx], true⟩, ⟨[star,uy], true⟩],
     [lit "WITH p AS (SELECT * FROM t x) SELECT ", .site 1 ("p","bad") d .plain, lit " AS v FROM p JOIN u y ON p.id = y.id"]⟩,
   ⟨"export", [⟨[tx], true⟩, ⟨[pp,uy], true⟩],
     [lit "WITH p AS (SELECT x.id AS v, x.a AS w FROM t x) SELECT ", .site 1 ("p","bad") d .plain,
      lit " AS v FROM p JOIN u y ON p.v = y.id"]⟩,
   ⟨"alias", [⟨[tx], true⟩, ⟨[pp,uy], true⟩],
     [lit "WITH p AS (SELECT x.id AS v, x.a AS w FROM t x) SELECT ", .site 1 ("q","k") d .plain,
      lit " AS v FROM p JOIN u y ON p.v = y.id"]⟩,
   ⟨"owner", [⟨[tx], true⟩, ⟨[pp,uy], true⟩],
     [lit "WITH p AS (SELECT x.id AS v, x.a AS w FROM t x) SELECT ", .site 1 ("p","c") d .plain,
      lit " AS v FROM p JOIN u y ON p.v = y.id"]⟩,
   ⟨"table", [⟨[tx], true⟩, xy],
     [lit "WITH p AS (SELECT x.id AS v FROM t x) SELECT ", .site 1 ("x","c") d .plain,
      lit " AS v FROM t x JOIN u y ON x.id = y.id"]⟩,
   ⟨"moved", [⟨[tx], true⟩, ⟨[pp,uy], false⟩],
     [lit "WITH p AS (SELECT x.id AS v, x.a AS w FROM t x) SELECT ", .site 1 ("p","bad") d .plain,
      lit " AS v FROM p JOIN ", .text "u" "t", lit " y ON p.v = y.id"]⟩]

def cases : List Case :=
  (frames.flatMap fun (fn,f) => shapes.flatMap fun (sn,a,b,c) => [true,false].flatMap fun al =>
    pool.flatMap fun d => pool.flatMap fun e => [some ("x","a"), some ("y","c"), some ("x","bad"), none].map fun g =>
      let (bs,ps) := f al a b c d e g
      ⟨fn ++ "-" ++ sn ++ (if al then "" else "-bare"), bs, ps⟩) ++
  (pool.flatMap fun d => [some ("x","v"), some ("y","c"), some ("x","a"), some ("x","bad"), none].map fun e =>
    let (bs,ps) := twice d e; ⟨"twice", bs, ps⟩) ++
  (pool.flatMap fun d => [some ("y","c"), some ("y","k"), some ("x","a"), some ("y","wrong"), none].map fun e =>
    let (bs,ps) := both d e; ⟨"both", bs, ps⟩) ++ peers ++ special

def Case.uses (c : Case) : List Use := c.pieces.filterMap fun
  | .text _ _ => none
  | .site i s d sl => some ⟨i,s,d,sl⟩

/-- Diagnoses in the small catalog, as `_validate_columns` reports them. For a
base table, other base tables with the same column restrict the edit. -/
def Case.query (c : Case) : Query :=
  let us := c.uses
  let bad := (us.map Use.key).eraseDups.filterMap fun k =>
    let rs := (c.blocks[k.1]?.map Block.roles).getD []
    if owns rs k.2 then none else
    if !(rs.any fun r => r.name == k.2.1) then some (k, Grant.qualify) else
    if !known rs k.2.1 then none else
    let physical := rs.any fun r => r.name == k.2.1 && r.base
    some (k, Grant.rebind (if physical then (rs.filter fun r =>
      r.base && r.name != k.2.1 && (r.cols.getD []).contains k.2.2).map Role.name else []))
  ⟨c.blocks, bad, us⟩

def Case.source (c : Case) := String.join (c.pieces.map fun
  | .text s _ => s
  | .site _ s _ _ => show' s)
def Case.draft (c : Case) := String.join (c.pieces.map fun
  | .text _ d => d
  | .site _ _ d _ => (d.map show').getD "7")
def Case.result (c : Case) : String :=
  match extract c.query with
  | none => "-"
  | some es => String.join (c.pieces.map fun
    | .text s _ => s
    | .site i s d sl => show' (apply es ⟨i,s,d,sl⟩))

def scripts : Nat → List (List Reply)
  | 0 => [[]]
  | n+1 => [] :: ([Reply.r,.p,.n,.a,.g].flatMap fun x => (scripts n).map (x :: ·))

def letter : Reply → Char | .r => 'r' | .p => 'p' | .n => 'n' | .a => 'a' | .g => 'g'

/-- Scripts end at their first accepted or declined reply. -/
def closed : List Reply → Bool
  | [] => true
  | [_] => true
  | x::xs => x != .a && x != .g && closed xs

def table : List String :=
  (cases.map fun c => "\t".intercalate ["edit", c.label, c.source, c.draft, c.result]) ++
  [1,2,3,5].flatMap fun k => ((scripts (min k 4)).filter closed).flatMap fun s => [true,false].map fun ok =>
    "\t".intercalate ["slot", toString k, String.ofList (s.map letter), toString ok,
      String.ofList (run false ok k [] s), String.ofList (run true ok k [] s)]

#guard (cases.filter fun c => (extract c.query).isSome).length > 0
#guard run true true 5 [] [.p,.r,.r,.r,.r] == ['m','m','m','m','S']
#guard run false true 5 [] [.p,.r,.r,.r,.r] == ['m','m','m','m','m']
#guard run false true 5 [] [.p,.r,.g] == ['m','m','m']
#guard run true true 5 [] [.p,.r,.g] == ['m','m','m','S']
#guard run true true 5 [] [.r,.r,.r,.r,.p] == ['m','m','m','m','m']
#guard run true true 5 [] [.p,.a] == ['m','M']
#guard run true false 1 [] [.p] == ['m']

end DraftBindings
