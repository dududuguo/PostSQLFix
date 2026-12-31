import Suite.Integration
set_option autoImplicit false
namespace Suite

/- Fixed-shape certificate for an untrusted translator. Joins are supplied
   as a layout from the SOURCE AST. A draft cannot choose their endpoints.
   The certificate must enumerate every write. The ordinary shape guard
   is stronger than checking only the diagnostics an LLM happened to quote. -/
structure Layout where
  level : Level
  sites : List Addr
  links : List Link
  deriving DecidableEq, Repr
structure EditAt where
  addr : Addr
  change : Change
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

def asWrite (x : EditAt) : Write :=
  ⟨x.addr,refCell x.change.old,refCell x.change.next⟩
def packetOf (src : Layout) (es : List EditAt) (links : List Link) : Request :=
  ⟨src.level,links,es.map EditAt.change⟩
def sameSite (l m : Link) : Bool :=
  {m with next := l.next} == l

def located (a b : Tree) (l : Link) :=
  l.leftAddr != l.rightAddr &&
  image a l.leftAddr == refCell l.old.lhs && image a l.rightAddr == refCell l.old.rhs &&
  image b l.leftAddr == refCell l.next.lhs && image b l.rightAddr == refCell l.next.rhs

def attest (a b : Tree) (src : Layout) (es : List EditAt) (ls : List Link) :=
  matchesTree a b (es.map asWrite) &&
  es.all (fun x => src.sites.contains x.addr) &&
  src.links.length == ls.length && (src.links.zip ls).all (fun (l,m) => sameSite l m) &&
  ls.all (located a b)

def Located (a b : Tree) (l : Link) :=
  l.leftAddr ≠ l.rightAddr ∧
  image a l.leftAddr = refCell l.old.lhs ∧ image a l.rightAddr = refCell l.old.rhs ∧
  image b l.leftAddr = refCell l.next.lhs ∧ image b l.rightAddr = refCell l.next.rhs
def Honest (a b : Tree) (src : Layout) (es : List EditAt) (ls : List Link) :=
  Represents (image a) (image b) (es.map asWrite) ∧
  (∀ x ∈ es, x.addr ∈ src.sites) ∧
  src.links = (src.links.zip ls).map (fun (l,m) => {m with next := l.next}) ∧
  src.links.length = ls.length ∧ ∀ l ∈ ls, Located a b l

/-- Layout and catalog are authoritative parameters. Edits and links are
    untrusted. No plan or monitor acceptance follows from this veto alone. -/
def screened (a b : Tree) (src : Layout) (es : List EditAt) (ls : List Link) :=
  attest a b src es ls && (boundary (packetOf src es ls)).isNone

structure ProjectionTargets : Prop where
  injective : Function.Injective refCell
  slot : ∀ a b l, located a b l = true ↔ Located a b l
  exact : ∀ a b src es ls, attest a b src es ls = true ↔ Honest a b src es ls
  noOmission : ∀ a b src es ls, attest a b src es ls →
    ∀ p, image a p ≠ image b p ↔ ∃ x ∈ es, x.addr = p
  noForeign : ∀ a b src es ls, attest a b src es ls → ∀ p, p ∉ src.sites → image a p = image b p
  noFiction : ∀ a b src es ls, attest a b src es ls → ∀ x ∈ es,
    image a x.addr = refCell x.change.old ∧ image b x.addr = refCell x.change.next ∧
    x.change.old ≠ x.change.next
  unique : ∀ a b src es ls fs ms, attest a b src es ls → attest a b src fs ms →
    es.Perm fs ∧ ls = ms
  locationOrder : ∀ a b src es ls, attest a b src es ls → ∀ (i : Nat) l,
    src.links[i]? = some l → ∃ m, ls[i]? = some m ∧ sameSite l m = true ∧ Located a b m
  noDuplicateWrites : ∀ a b src es ls, attest a b src es ls → (es.map EditAt.addr).Nodup
  replay : ∀ a b c src es ls ms, attest a b src es ls → attest a c src es ms → b = c
  equivalent : ∀ a b src es ls, screened a b src es ls = true ↔
    Honest a b src es ls ∧ Ordinary (packetOf src es ls)
  realEdits : ∀ a b src es ls, screened a b src es ls → ∀ x ∈ es,
    ¬ ValidRole src.level x.change.old ∧ ValidRole src.level x.change.next
  noCollapse : ∀ a b src es ls, screened a b src es ls → ∀ l ∈ ls,
    l.old ≠ l.next → l.next.lhs.role ≠ l.next.rhs.role
  rejectGhost : ∀ a b src es ls, attest a b src es ls → es = [] → a = b

end Suite
