import Suite.Bags
import Suite.Search
set_option autoImplicit false
namespace Suite

/- Strong specialization for a fixed JOIN layout. The caller supplies a
   trusted source layout and snapshot tests indexed by the exact operand.
   The candidate's own claimed permit list is never consulted. -/
def constrain {L R : Type} (E : Environment) (tests : List (Bag.Test L R)) : Environment :=
  {E with redirects := Bag.certified tests}

structure Certificate where
  layout : Layout
  edits : List EditAt
  links : List Link

def packet (c : Certificate) := packetOf c.layout c.edits c.links

def aligned (E : Environment) (s : Session) (t : Tree) (c : Certificate) :=
  match E.compile s.current t with
  | none => false
  | some ev => ev.blocks.contains (packet c)

def admitRoute {L R : Type} (E : Environment) (tests : List (Bag.Test L R))
    (s : Session) (t : Tree) (c : Certificate) (ch : Channel) (r : Option ProofOfRun) :=
  if attest s.current t c.layout c.edits c.links && aligned E s t c then
    ready (constrain E tests) s t ch r
  else none

def describes (e : Permit) (db : Nat) (l : Link) :=
  (l.old.rhs = l.next.rhs ∧ e = ⟨db,l.block,l.ordinal,l.old.lhs,l.next.lhs,l.old.rhs⟩) ∨
  (l.old.lhs = l.next.lhs ∧ e = ⟨db,l.block,l.ordinal,l.old.rhs,l.next.rhs,l.old.lhs⟩)

structure CertifiedTargets : Prop where
  acceptance : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r,
    (admitRoute E qs s t c ch r).isSome ↔
    Honest s.current t c.layout c.edits c.links ∧
    (∃ ev, E.compile s.current t = some ev ∧ packet c ∈ ev.blocks) ∧
    ∃ bs, FromSource (constrain E qs) s t ch r bs
  ignoreUntrusted : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r other,
    admitRoute {E with redirects := other} qs s t c ch r = admitRoute E qs s t c ch r
  zeroEvidence : ∀ E s t c ch r u,
    admitRoute E ([] : List (Bag.Test Nat Nat)) s t c ch r = some u →
    screened s.current t c.layout c.edits c.links = true
  grounded : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u → ∀ l ∈ c.links, Located s.current u.current l
  noCollapse : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u → ∀ l ∈ c.links, l.old ≠ l.next → Connect l
  exactSupport : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u → ∀ l ∈ c.links, ¬ LinkOK l →
      ∃ p ∈ Bag.certified qs, describes p E.snapshot l
  concrete : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u → ∀ l ∈ c.links, ¬ LinkOK l →
      ∃ e ∈ qs, describes e.label E.snapshot l ∧
      (∃ x ∈ e.left, ∃ y ∈ e.right, e.actual x y = .yes) ∧
      ∀ outer, Bag.run outer e.expected e.left e.right = Bag.run outer e.actual e.left e.right
  authorizedWrites : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u → ∀ l ∈ c.links, ¬ LinkOK l →
      ∃ op ∈ menuOf E s, op.family = .redirect ∧
        (carries op l.leftAddr l.rightAddr l.old.lhs l.next.lhs l.old.rhs ∨
         carries op l.rightAddr l.leftAddr l.old.rhs l.next.rhs l.old.lhs)
  noHiddenEdits : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u →
    ∀ p, image s.current p ≠ image u.current p ↔ ∃ x ∈ c.edits, x.addr = p
  noPrivilege : ∀ {L R} E (qs : List (Bag.Test L R)) s t c a b r,
    admitRoute E qs s t c a r = admitRoute E qs s t c b r
end Suite
