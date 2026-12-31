import Std

namespace MissingTableMenu

-- One item per physical occurrence of the diagnosed name, excluding CTEs.
structure Site where
  reads : List String
  clear : Bool

def offers (sites : List Site) (columns : List String)
    (related frame fresh : Bool) : Bool :=
  related && frame && fresh && !sites.isEmpty &&
  sites.all fun s => s.clear && !s.reads.isEmpty &&
    s.reads.all fun c => columns.contains c

theorem exact (ss : List Site) (cs : List String) (r f n : Bool) :
    offers ss cs r f n = true ↔
    r = true ∧ f = true ∧ n = true ∧ ss ≠ [] ∧
    ∀ s ∈ ss, s.clear = true ∧ s.reads ≠ [] ∧ ∀ c ∈ s.reads, c ∈ cs := by
  simp [offers, List.all_eq_true, and_assoc]

theorem noPartial (ss : List Site) (cs : List String) (r f n : Bool)
    (s : Site) (hs : s ∈ ss) (c : String) (hc : c ∈ s.reads) (miss : c ∉ cs) :
    offers ss cs r f n = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact miss (((exact ss cs r f n).mp h).2.2.2.2 s hs |>.2.2 c hc)

theorem order (ss ts : List Site) (cs : List String) (r f n : Bool)
    (p : ss.Perm ts) : offers ss cs r f n = offers ts cs r f n := by
  have e : ss = [] ↔ ts = [] := by
    simpa using (show ss.length = 0 ↔ ts.length = 0 by rw [p.length_eq])
  apply Bool.eq_iff_iff.mpr
  simp only [exact, ne_eq, e, p.mem_iff]

-- A numbered choice submits a proposal. NONE never edits a statement.
def submit (menu : List String) (choice : Nat) : Option String :=
  match choice with
  | 0 => none
  | i+1 => menu[i]?

theorem selected (menu : List String) (i : Nat) (sql : String)
    (h : submit menu i = some sql) : sql ∈ menu := by
  cases i with
  | zero => contradiction
  | succ j => exact List.mem_of_getElem? h

#print axioms exact
#print axioms noPartial
#print axioms order
#print axioms selected

-- Preflight sees the current ledger's verdict, never a database receipt.
def screen (menu : List String) (reject : String → Option String) :=
  menu.filter fun q => (reject q).isNone

theorem screened (menu : List String) (reject : String → Option String) (q : String) :
    q ∈ screen menu reject ↔ q ∈ menu ∧ reject q = none := by
  simp [screen]

theorem selectedFresh (menu : List String) (reject : String → Option String)
    (i : Nat) (q : String) (h : submit (screen menu reject) i = some q) :
    q ∈ menu ∧ reject q = none :=
  (screened menu reject q).mp (selected _ i q h)

#print axioms screened
#print axioms selectedFresh
end MissingTableMenu

namespace LookupHint

structure Edge where
  source : String
  dest : String
  key : String
  other : String
  deriving DecidableEq

-- Lowercase identifiers, single-column keys only. This distinguishes
-- names, not functional dependencies or the equivalence of two joins.
def namesTarget (e : Edge) : Bool :=
  e.key == e.other && e.other == e.dest ++ "_key"

theorem identifies (e : Edge) :
    namesTarget e = true ↔ e.key = e.other ∧ e.other = e.dest ++ "_key" := by
  simp [namesTarget]

theorem uniqueKey (a b : Edge) (h : a.dest = b.dest)
    (ha : namesTarget a) (hb : namesTarget b) : a.key = b.key := by
  obtain ⟨i,j⟩ := (identifies a).mp ha
  obtain ⟨k,l⟩ := (identifies b).mp hb
  rw [i,j,k,l,h]

#print axioms identifies
#print axioms uniqueKey
end LookupHint
