import Proofs.ScopeCTE.Scope

/-!
S-Bind and the missing-source case of S-Join, for one qualified column use.
The caller supplies visible blocks (nearest first) and permitted FK paths.
A path carries its ordered key pairs and the declarations it adds at the
use site. This experiment neither builds paths nor authorizes whole patches.
-/
set_option autoImplicit false
namespace PostSQLFix.BindingOptions
open PostSQLFix.ScopeCTE.Scope

abbrev Ref := String × String

structure Path where
  keys : List (String × String)
  added : Block
  deriving DecidableEq, Repr

/-- Specification using the existing forward resolver. -/
def Binds (ctx : Context) (r : Ref) : Prop :=
  ∃ i, resolve r.1 r.2 ctx = .bound i r.2

/-- Enumerate the qualified references supplied by a block. -/
def exports (b : Block) : List Ref :=
  b.flatMap fun p =>
    (p.2.columns.filter fun c => hits b p.1 == [p] && p.2.columns.count c == 1).map
      (fun c => (p.1, c))

/-- A nearer alias hides an outer alias even when it lacks the column. -/
def visible : Context → List Ref
  | [] => []
  | b :: bs => exports b ++ (visible bs).filter fun r => (hits b r.1).isEmpty

/-- Keep the sources and vary the reference, or keep the reference and
vary the source extension. Keep distinct paths to the same declaration. -/
def options (b : Block) (outer : Context) (r : Ref) (paths : List Path) :
    List Ref × List Path :=
  let names := visible (b :: outer)
  if names.contains r then ([], [])
  else (names, paths.filter fun p =>
    (hits b r.1).isEmpty && (exports p.added).contains r)

private theorem exports_iff (b : Block) (r : Ref) :
    r ∈ exports b ↔ ∃ s, hits b r.1 = [(r.1, s)] ∧ s.columns.count r.2 = 1 := by
  obtain ⟨a, c⟩ := r
  simp only [exports, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, s⟩, _, y, ⟨_, hu, hn⟩, rfl, rfl⟩
    exact ⟨s, hu, hn⟩
  · rintro ⟨s, hu, hn⟩
    have hm : (a, s) ∈ hits b a := by rw [hu]; simp
    have hc : c ∈ s.columns := List.count_pos_iff.mp (by rw [hn]; decide)
    exact ⟨(a, s), List.mem_of_mem_filter hm, c, ⟨hc, hu, hn⟩, rfl, rfl⟩

private theorem binds_cons (b : Block) (bs : Context) (r : Ref) :
    Binds (b :: bs) r ↔
      (∃ s, hits b r.1 = [(r.1, s)] ∧ s.columns.count r.2 = 1) ∨
      (hits b r.1 = [] ∧ Binds bs r) := by
  have silent : hits b r.1 = [] ↔ ∀ p ∈ b, p.1 ≠ r.1 := by
    simp [hits, List.filter_eq_nil_iff]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨inner, block, rest, s, eq, h, hu, hr, hn⟩ :=
      (Proofs.exactResolution _ _ _ _).mp hi
    cases inner with
    | nil =>
      cases eq
      exact .inl ⟨s, hu, hn⟩
    | cons first inner =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      exact .inr ⟨silent.mpr (h _ (by simp)), i, (Proofs.exactResolution _ _ _ _).mpr
        ⟨inner, block, rest, s, tail, fun u m => h u (by simp [m]), hu, hr, hn⟩⟩
  · rintro (⟨s, hu, hn⟩ | ⟨noneHere, i, hi⟩)
    · exact ⟨s.role, (Proofs.exactResolution _ _ _ _).mpr
        ⟨[], b, bs, s, rfl, by simp [Silent], hu, rfl, hn⟩⟩
    · exact ⟨i, by simpa [resolve, noneHere] using hi⟩

/-- Reverse enumeration agrees with forward resolution, including shadowing. -/
theorem visible_iff (ctx : Context) (r : Ref) : r ∈ visible ctx ↔ Binds ctx r := by
  induction ctx with
  | nil => simp [visible, Binds, resolve]
  | cons b bs ih => simp [visible, exports_iff, binds_cons, ih, and_comm]

/-- On a failed use, appending declarations can fix the reference exactly
when the current block does not own the alias and the addition supplies it. -/
theorem append_iff (b extra : Block) (outer : Context) (r : Ref)
    (failed : ¬ Binds (b :: outer) r) :
    Binds ((b ++ extra) :: outer) r ↔ hits b r.1 = [] ∧ r ∈ exports extra := by
  rw [binds_cons] at failed ⊢
  rw [exports_iff, show hits (b ++ extra) r.1 = hits b r.1 ++ hits extra r.1 by
    simp [hits]]
  cases h : hits b r.1 with
  | nil =>
    have houter : ¬ Binds outer r := fun x => failed (.inr ⟨h, x⟩)
    simp [houter]
  | cons p ps =>
    cases k : hits extra r.1 with
    | nil => simpa [h] using failed
    | cons q qs => simp

/-- Exact for the two given single-operator scopes, before ranking or truncation. -/
theorem options_exact (b : Block) (outer : Context) (r : Ref) (paths : List Path) :
    (∀ t, t ∈ (options b outer r paths).1 ↔ ¬ Binds (b :: outer) r ∧ Binds (b :: outer) t) ∧
    (∀ p, p ∈ (options b outer r paths).2 ↔
      ¬ Binds (b :: outer) r ∧ p ∈ paths ∧ Binds ((b ++ p.added) :: outer) r) := by
  by_cases h : Binds (b :: outer) r
  · simp [options, visible_iff, h]
  · constructor
    · intro t
      simp [options, visible_iff, h]
    · intro p
      rw [append_iff b p.added outer r h]
      simp [options, visible_iff, h]

namespace Example

def orders : Block := [("o", ⟨1, ["order_id", "buyer_id", "seller_id"]⟩)]
def account : Block := [("account", ⟨2, ["account_id", "district_id"]⟩)]
def buyer : Path := ⟨[("o.buyer_id", "account.account_id")], account⟩
def seller : Path := ⟨[("o.seller_id", "account.account_id")], account⟩
def wanted : Ref := ("account", "district_id")
def wrongOwner : Ref := ("o", "district_id")

/-- Two legal paths to the same table remain two choices. Adding that table
alone cannot fix a read still qualified by the orders alias. -/
theorem cases_checked :
    (options orders [] wanted [buyer, seller]).2 = [buyer, seller] ∧
    (options orders [] wrongOwner [buyer, seller]).2 = [] ∧
    wanted ∉ (options orders [] wrongOwner [buyer, seller]).1 ∧
    wanted ∈ (options (orders ++ account) [] wrongOwner []).1 ∧
    (options (orders ++ account) [] wanted [buyer, seller]) = ([], []) ∧
    wanted ∉ visible [[("account", ⟨3, ["id"]⟩)], account] ∧
    wanted ∉ visible [[("account", ⟨4, ["district_id", "district_id"]⟩)]] ∧
    wanted ∉ visible [account ++ account] := by decide

end Example

#check exports_iff
#check binds_cons
#check visible_iff
#check append_iff
#check options_exact
#check Example.cases_checked
#print axioms exports_iff
#print axioms binds_cons
#print axioms visible_iff
#print axioms append_iff
#print axioms options_exact
#print axioms Example.cases_checked

end PostSQLFix.BindingOptions
