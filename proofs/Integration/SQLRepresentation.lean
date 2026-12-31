import Std
set_option autoImplicit false

/- Canonical SELECT fragment over t and u with their id columns.
   Each predicate retains its complete token, including the literal. The
   parser has no access to the candidate, the plan or a pretty-printer. -/
namespace SelectSQL

inductive Expr where
  | x | y | signedX | routineX
  deriving DecidableEq, Repr

structure Query where
  field : Expr
  joined : Bool
  predicate : Option String
  grouped : Bool
  deriving DecidableEq, Repr

/-- Declarative grammar, including the exact join condition and clause order. -/
def projection : Expr → List String
  | .x => ["u.x"]
  | .y => ["u.y"]
  | .signedX => ["CAST(u.x","AS","SIGNED)"]
  | .routineX => ["F_SQLFIX(u.x)"]

def source (j : Bool) : List String :=
  if j then ["JOIN","u","ON","t.id=u.id"] else []

def tail (w : Option String) (g : Bool) : List String :=
  (match w with | none => [] | some p => ["WHERE",p]) ++
  (if g then ["GROUP","BY","u.id"] else [])

def words (q : Query) :=
  ["SELECT"] ++ projection q.field ++ ["FROM","t"] ++ source q.joined ++ tail q.predicate q.grouped

def Literal (p : String) : Prop :=
  ∃ digits : List Char, p.toList = ['t','.','i','d','='] ++ digits ∧
    digits ≠ [] ∧ ∀ c ∈ digits, c.isDigit = true

def literalOK (p : String) : Bool :=
  match p.toList with
  | 't'::'.'::'i'::'d'::'='::ds => !ds.isEmpty && ds.all Char.isDigit
  | _ => false

theorem literal_iff (p : String) : literalOK p = true ↔ Literal p := by
  unfold literalOK Literal
  split
  · rename_i eq
    simp [eq]
  · rename_i h
    constructor
    · intro impossible; contradiction
    · rintro ⟨ds,eq,_⟩
      exact False.elim (h ds eq)

def Supported (q : Query) : Prop := ∀ p, q.predicate = some p → Literal p

def inDomain (q : Query) : Bool :=
  q.predicate.all literalOK

theorem domain_iff (q : Query) : inDomain q = true ↔ Supported q := by
  unfold inDomain Supported
  cases q.predicate <;> simp [literal_iff]

def sentence : List String → String
  | [] => ""
  | [w] => w
  | w::v::ws => w ++ " " ++ sentence (v::ws)

def Spells (sql : String) (q : Query) : Prop :=
  sql = sentence (words q) ∧ Supported q

/- Preserve empty tokens. No normalizing or ignoring trailing clauses. -/
private def scan : List Char → List Char → List String
  | [], acc => [String.ofList acc]
  | c::cs, acc =>
    if c = ' ' then String.ofList acc :: scan cs [] else scan cs (acc ++ [c])

private def tokens (sql : String) := scan sql.toList []

private theorem scan_append (cs rest : List Char) (h : ' ' ∉ cs) (acc : List Char) :
    scan (cs ++ rest) acc = scan rest (acc ++ cs) := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    have ne : c ≠ ' ' := fun e => h (by simp [e])
    rw [List.cons_append, scan, if_neg ne, ih (fun he => h (List.mem_cons_of_mem _ he))]
    simp

private theorem tokenize (ws : List String) (h : ∀ w ∈ ws, ' ' ∉ w.toList) (ne : ws ≠ []) :
    tokens (sentence ws) = ws := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    have ok := h w (by simp)
    cases ws with
    | nil =>
      have e := scan_append w.toList [] ok []
      simpa [tokens, sentence,scan] using e
    | cons v vs =>
      have next := ih (fun t ht => h t (List.mem_cons_of_mem w ht)) (by simp)
      unfold tokens at *
      rw [sentence, String.toList_append, String.toList_append, List.append_assoc,
        scan_append _ _ ok, List.nil_append]
      change scan (' ' :: (sentence (v :: vs)).toList) _ = _
      rw [scan, if_pos rfl, String.ofList_toList, next]

private theorem tight (q : Query) (h : Supported q) : ∀ w ∈ words q, ' ' ∉ w.toList := by
  have fix₁ : ∀ w ∈ projection q.field, ' ' ∉ w.toList := by cases q.field <;> decide
  have fix₂ : ∀ w ∈ source q.joined, ' ' ∉ w.toList := by cases q.joined <;> decide
  have fix₃ : ∀ w ∈ (if q.grouped then ["GROUP","BY","u.id"] else []), ' ' ∉ w.toList :=
    by cases q.grouped <;> decide
  have fix₄ : ∀ w ∈ (match q.predicate with | none => [] | some v => ["WHERE",v]),
      ' ' ∉ w.toList := by
    cases hw : q.predicate with
    | none => simp
    | some p =>
      obtain ⟨ds,eq,_,digits⟩ := h p hw
      have dn : ' ' ∉ ds := fun e => (by have := digits ' ' e; contradiction)
      simp [eq,dn]
  simp only [words,tail, List.mem_append,or_imp,forall_and]
  exact ⟨⟨⟨⟨by decide,fix₁⟩,by decide⟩,fix₂⟩,fix₄,fix₃⟩

private def readTail : List String → Option (Option String × Bool)
  | [] => some (none,false)
  | ["GROUP","BY","u.id"] => some (none,true)
  | ["WHERE",p] =>
    if literalOK p then some (some p,false) else none
  | ["WHERE",p,"GROUP","BY","u.id"] =>
    if literalOK p then some (some p,true) else none
  | _ => none

private def readFrom : List String → Option (Bool × List String)
  | "FROM"::"t"::"JOIN"::"u"::"ON"::"t.id=u.id"::xs => some (true,xs)
  | "FROM"::"t"::xs => some (false,xs)
  | _ => none

private def readField : List String → Option (Expr × List String)
  | "SELECT"::"u.x"::xs => some (.x,xs)
  | "SELECT"::"u.y"::xs => some (.y,xs)
  | "SELECT"::"CAST(u.x"::"AS"::"SIGNED)"::xs => some (.signedX,xs)
  | "SELECT"::"F_SQLFIX(u.x)"::xs => some (.routineX,xs)
  | _ => none

def parse (sql : String) : Option Query := do
  let ws := tokens sql
  guard (sentence ws == sql)
  let (e,front) ← readField ws
  let (j,back) ← readFrom front
  let (w,g) ← readTail back
  return ⟨e,j,w,g⟩

private theorem tail_sound {xs w g} (h : readTail xs = some (w,g)) :
    xs = tail w g ∧ ∀ p, w = some p → Literal p := by
  unfold readTail at h
  split at h
  · cases h; simp [tail]
  · cases h; simp [tail]
  · split at h
    · rename_i ok
      cases h
      simpa [tail,literal_iff] using ok
    · contradiction
  · split at h
    · rename_i ok
      cases h
      simpa [tail,literal_iff] using ok
    · contradiction
  · contradiction

private theorem from_sound {xs j rest} (h : readFrom xs = some (j,rest)) :
    xs = ["FROM","t"] ++ source j ++ rest := by
  unfold readFrom at h
  split at h <;> cases h <;> rfl

private theorem field_sound {xs e rest} (h : readField xs = some (e,rest)) :
    xs = ["SELECT"] ++ projection e ++ rest := by
  unfold readField at h
  split at h <;> cases h <;> rfl

private theorem tail_complete (w g) (ok : ∀ p, w = some p → Literal p) :
    readTail (tail w g) = some (w,g) := by
  cases w with
  | none => cases g <;> rfl
  | some p =>
    have valid := (literal_iff p).mpr (ok p rfl)
    cases g <;> simp [tail, readTail, valid]

theorem parse_iff (sql : String) (q : Query) : parse sql = some q ↔ Spells sql q := by
  constructor
  · intro h
    unfold parse at h
    dsimp only at h
    cases h0 : sentence (tokens sql) == sql with
    | false => simp [h0, guard] at h; contradiction
    | true =>
      cases h1 : readField (tokens sql) with
      | none => simp [h0, h1, guard] at h
      | some u =>
        obtain ⟨e,xs⟩ := u
        cases h2 : readFrom xs with
        | none => simp [h0, h1, h2, guard] at h
        | some v =>
          obtain ⟨j,ys⟩ := v
          cases h3 : readTail ys with
          | none => simp [h0, h1, h2, h3, guard] at h
          | some z =>
            obtain ⟨w,g⟩ := z
            simp [h0, h1, h2, h3, guard] at h
            subst q
            obtain ⟨last,ok⟩ := tail_sound h3
            have ws := field_sound h1
            rw [from_sound h2, last] at ws
            have eq : tokens sql = words ⟨e,j,w,g⟩ := by simpa [words] using ws
            rw [eq] at h0
            exact ⟨(beq_iff_eq.mp h0).symm,ok⟩
  · rintro ⟨same,ok⟩
    have ws : tokens sql = words q := by
      rw [same]
      exact tokenize (words q) (tight q ok) (by simp [words])
    obtain ⟨e,j,w,g⟩ := q
    have step₁ : readField (words ⟨e,j,w,g⟩) =
        some (e,["FROM","t"] ++ source j ++ tail w g) := by cases e <;> rfl
    have step₂ : readFrom (["FROM","t"] ++ source j ++ tail w g) = some (j,tail w g) := by
      cases j <;> cases w <;> cases g <;> rfl
    have eq : (sentence (words ⟨e,j,w,g⟩) == sql) = true := beq_iff_eq.mpr same.symm
    simp only [parse,ws,eq,step₁,guard,↓reduceIte,Option.pure_def,Option.bind_eq_bind,
      Option.bind_some,step₂,tail_complete w g ok]

theorem unambiguous {sql p q} (a : Spells sql p) (b : Spells sql q) : p = q :=
  Option.some.inj (((parse_iff sql p).mpr a).symm.trans ((parse_iff sql q).mpr b))

end SelectSQL
