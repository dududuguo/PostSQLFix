import Std

/- Only direct ORDER BY identifiers in the current SELECT block. A witness
   points to one explicit output slot. Resolution is specified by a split of
   the projection, independently of the candidate generator's filtering pass.
   Names in this model are normalized. Parsing, catalog completeness and
   collecting all visible inputs are adapter obligations. -/
namespace OrderAlias

structure Output where
  label : String
  explicitName : Bool
  deriving DecidableEq

inductive Place | orderTerm | windowOrder | orderExpression | input
  deriving DecidableEq

def NoRead (name : String) (xs : List Output) :=
  ∀ x ∈ xs, x.label ≠ name

def Addresses (place : Place) (name : String) (outs : List Output)
    (inputs : List String) (index : Nat) : Prop :=
  place = .orderTerm ∧ name ∉ inputs ∧
  ∃ l r, outs = l ++ ⟨name,true⟩ :: r ∧ l.length = index ∧
    NoRead name l ∧ NoRead name r

def named (name : String) (xs : List Output) :=
  xs.filter fun x => x.label == name

def allows (place : Place) (name : String) (outs : List Output)
    (catalog : List String) : Bool :=
  place == .orderTerm && !catalog.contains name &&
    named name outs == [⟨name,true⟩]

theorem noneIff (n : String) (xs : List Output) :
    named n xs = [] ↔ NoRead n xs := by
  simp [named, NoRead, List.filter_eq_nil_iff]

theorem splitIff (n : String) (xs : List Output) :
    named n xs = [⟨n,true⟩] ↔ ∃ l r, xs = l ++ ⟨n,true⟩ :: r ∧ NoRead n l ∧ NoRead n r := by
  constructor
  · induction xs with
    | nil => simp [named]
    | cons x xs ih =>
      by_cases hx : x.label = n
      · intro h
        have e : x = ⟨n,true⟩ ∧ named n xs = [] := by simpa [named,hx] using h
        exact ⟨[],xs,by rw [e.1];rfl,by simp [NoRead],(noneIff n xs).mp e.2⟩
      · intro h
        obtain ⟨l,r,hr,hl,hrr⟩ := ih (by simpa [named,hx] using h)
        exact ⟨x::l,r,by simp [hr],by simp [NoRead,hx];exact hl,hrr⟩
  · rintro ⟨l,r,rfl,hl,hr⟩
    have a := (noneIff _ _).mpr hl
    have b := (noneIff _ _).mpr hr
    unfold named at a b ⊢
    rw [List.filter_append,List.filter_cons,a,b]
    simp

theorem exact (p : Place) (n : String) (xs : List Output) (all : List String) :
    allows p n xs all = true ↔ ∃ i, Addresses p n xs all i := by
  have no : (!all.contains n) = true ↔ n ∉ all := by simp
  simp only [allows,Bool.and_eq_true,beq_iff_eq,no,
             splitIff,Addresses]
  constructor
  · rintro ⟨⟨hp,hn⟩,l,r,h,a,b⟩
    exact ⟨l.length,hp,hn,l,r,h,rfl,a,b⟩
  · rintro ⟨_,hp,hn,l,r,h,_,a,b⟩
    exact ⟨⟨hp,hn⟩,l,r,h,a,b⟩

theorem resolution (p : Place) (n : String) (xs : List Output) (all : List String)
    (ok : allows p n xs all = true) :
    ∃ i, ∀ inputs : List String, (∀ a ∈ inputs, a ∈ all) → Addresses p n xs inputs i := by
  obtain ⟨i,hp,hn,h⟩ := (exact _ _ _ _).mp ok
  exact ⟨i,fun ys sub => ⟨hp,fun mem => hn (sub _ mem),h⟩⟩

theorem unchanged (p : Place) (n : String) (xs : List Output)
    (old new all : List String) (ok : allows p n xs all = true)
    (a : ∀ k ∈ old, k ∈ all) (b : ∀ k ∈ new, k ∈ all) :
    ∃ i, Addresses p n xs old i ∧ Addresses p n xs new i := by
  obtain ⟨i,h⟩ := resolution p n xs all ok
  exact ⟨i,h old a,h new b⟩

theorem localOnly (p : Place) (n : String) (xs : List Output) (all : List String)
    (h : p ≠ .orderTerm ∨ n ∈ all) : allows p n xs all = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨_,h₁,h₂,_⟩ := (exact _ _ _ _).mp he
  exact h.elim (· h₁) h₂

#guard allows .orderTerm "n" [⟨"x",false⟩,⟨"n",true⟩] ["k"]
#guard !allows .orderTerm "n" [⟨"n",true⟩,⟨"n",false⟩] []
#guard !allows .orderTerm "n" [⟨"n",true⟩] ["n"]
#guard !allows .windowOrder "n" [⟨"n",true⟩] []

#print axioms noneIff
#print axioms splitIff
#print axioms exact
#print axioms resolution
#print axioms unchanged
#print axioms localOnly
end OrderAlias

open OrderAlias

def main : IO Unit := do
  let alternatives : List Output := [⟨"x",false⟩,⟨"n",false⟩,⟨"n",true⟩,⟨"z",true⟩]
  for (p,i) in [Place.orderTerm, .windowOrder, .orderExpression, .input].zipIdx do
    for (a,j) in alternatives.zipIdx do
      for (b,k) in alternatives.zipIdx do
        for (cols,l) in [["x"],["x","n"]].zipIdx do
          IO.println s!"sort {i} {j} {k} {l} {allows p "n" [a,b] cols}"
