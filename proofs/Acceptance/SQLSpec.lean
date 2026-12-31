import AC
import Text
set_option autoImplicit false

/- Binding instance. Only the declarative SQL relations and data types from
   the upstream suite are used here. No call to the analyzer, ledger, gate,
   replay, candidate constructor, publisher or executable adapter. -/
namespace AC.SQL
open P0 P0.Spec
abbrev Driver := P0.Text.Driver
abbrev Trail := AC.Prefix Query

def rootQuery (d : Driver) := (d.parse d.original).getD []
def job (d : Driver) : Job Query Offer :=
  ⟨d.original,rootQuery d,Offer.target,d.printSQL,d.k,d.limit⟩

/-- A wire address is reconstructed by decomposing the lexical declaration
    list. Absolute offset identifies a location in ONE version only. -/
def address (db : Catalog) (q : Query) (k : Raw) (f : Fault) :=
  ∃ x b left s right, At db q x f ∧ q[f.role.owner]? = some b ∧
    b.sources = left ++ s :: right ∧ mentions x.ref s ∧ s.table = f.role.table ∧
    k = .binding (.bound (P0.path q x.reader) (P0.path q f.role.owner)
      (.physical s.table left.length) f.field)

def correspondence (db : Catalog) (q : Query) (a : Offer) :=
  (∀ k, k ∈ a.proof.previous ↔ ∃ f, address db q k f) ∧
  (∀ k, k ∈ a.proof.proposed ↔ ∃ f, address db a.target k f) ∧
  ∀ k u, (k,u) ∈ a.proof.links ↔ ∃ f, address db q k f ∧ address db a.target u f

/-- The exact cursor contains an ordered list. Reconstruct its serialization
    from committed syntax. The no-return rule itself never consults this list. -/
def ordered (db : Catalog) (q : Query) (xs : List Fault) :=
  ∃ labels : List (Option Fault), labels.length = (sites q).length ∧
    (∀ x z, (x,z) ∈ (sites q).zip labels → ∀ f, z = some f ↔ At db q x f) ∧
    xs = labels.reduceOption.eraseDups

def retired (db : Catalog) : List Query → Query → List Fault → Prop
  | [], _, h => h = []
  | prev::rest, q, h => ∃ prior xs,
      retired db rest prev prior ∧ ordered db prev xs ∧
      ∃ gone, List.Sublist gone xs ∧
        (∀ f, f ∈ gone ↔ Present db prev f ∧ ¬Present db q f) ∧ h = prior ++ gone

def stamp (d : Driver) (s : Trail) (r : Request) :=
  ∃ h, retired d.db s.earlier s.here h ∧
    r = ⟨d.session,d.executor,d.snapshot,rootQuery d,
         ⟨s.here,h,s.earlier.length,s.retries,s.spent⟩⟩

def initial (d : Driver) :=
  ∃ q, d.parse d.original = some q ∧
    let r : Request := ⟨d.session,d.executor,d.snapshot,q,⟨q,[],0,0,0⟩⟩
    let call : P0.Text.Call := ⟨r,d.original,d.original⟩
    d.observe call = some ⟨call,.sql⟩

def observed (d : Driver) (s : Trail) (sql : String) :=
  d.parse sql = some s.here ∧ ∃ r, stamp d s r ∧
    let call : P0.Text.Call := ⟨r,d.original,sql⟩
    d.observe call = some ⟨call,.rows⟩ ∨ d.observe call = some ⟨call,.empty⟩

def meaning (d : Driver) : Meaning Query Offer Fault :=
  ⟨initial d, Supported d.db, Present d.db, fun s a => stamp d s a.source,
   fun q a => FrameOK d.db q a.target, correspondence d.db, observed d⟩

def Accepts (d : Driver) (xs : List Offer) (sql : String) :=
  AC.Accept (job d) (meaning d) xs sql
end AC.SQL
