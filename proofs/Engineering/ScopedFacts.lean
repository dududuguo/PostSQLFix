import Std
namespace ScopedFacts

-- A record's identity includes the period. The bag of witnesses need not
-- have distinct physical rows. Membership is tested against one witness,
-- never by independently matching the different components of the key.
variable {W F G A T : Type}
def feed (grp : G → W → Bool) (linked : F → W → Bool)
    (passes : F → Bool) (g : G) (ws : List W) (fs : List F) : List F :=
  fs.filter fun f => passes f && ws.any (fun w => grp g w && linked f w)

theorem member (grp : G → W → Bool) (link : F → W → Bool)
    (p : F → Bool) (g : G) (ws : List W) (fs : List F) (f : F) :
    f ∈ feed grp link p g ws fs ↔ f ∈ fs ∧ p f ∧ ∃ w ∈ ws, grp g w ∧ link f w := by
  simp [feed,List.any_eq_true]

theorem multiplicity (grp : G → W → Bool) (link : F → W → Bool)
    (p : F → Bool) (g : G) (ws : List W) (fs : List F) :
    (feed grp link p g ws fs).Sublist fs := List.filter_sublist

theorem noRepeat (ident : F → T) (grp : G → W → Bool)
    (link : F → W → Bool) (p : F → Bool) (g : G) (ws : List W) (fs : List F)
    (h : (fs.map ident).Nodup) :
    ((feed grp link p g ws fs).map ident).Nodup :=
  h.sublist ((multiplicity grp link p g ws fs).map ident)

theorem duplicateProgram (grp : G → W → Bool) (link : F → W → Bool)
    (p : F → Bool) (g : G) (w : W) (ws : List W) (fs : List F) :
    feed grp link p g (w::w::ws) fs = feed grp link p g (w::ws) fs := by
  simp [feed]

def qualified (link : F → W → Bool) (p : F → Bool) (ws : List W) (fs : List F) :=
  ws.filter (fun w => fs.any (fun f => link f w && p f))

theorem sameRows (grp : G → W → Bool) (link : F → W → Bool)
    (p : F → Bool) (g : G) (ws : List W) (fs : List F) :
    feed grp link p g (qualified link p ws fs) fs = feed grp link p g ws fs := by
  apply List.filter_congr
  intro f hf
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.and_eq_true,qualified,List.mem_filter]
  constructor
  · rintro ⟨ok,w,⟨hw,_⟩,hg,hl⟩
    exact ⟨ok,w,hw,hg,hl⟩
  · rintro ⟨ok,w,hw,hg,hl⟩
    exact ⟨ok,w,⟨hw,f,hf,hl,ok⟩,hg,hl⟩

-- HAVING and projection use exactly the same group and fact bag.
-- A predicate sees the original aggregate too. No distributivity of AVG,
-- STDDEV or any other aggregate is assumed.
def evaluate (old : G → A) (bag : G → List F) (keep : G → A → List F → Bool)
    (out : G → A → List F → T) (gs : List G) :=
  gs.filterMap fun g => if keep g (old g) (bag g) then some (out g (old g) (bag g)) else none

theorem having (old : G → A) (bag : G → List F) (keep : G → A → List F → Bool)
    (out : G → A → List F → T) (gs : List G) :
    evaluate old bag keep out gs =
    (gs.filter (fun g => keep g (old g) (bag g))).map (fun g => out g (old g) (bag g)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold evaluate at *
    by_cases h : keep g (old g) (bag g) <;> simp [h,ih]

theorem sameGrain (old : G → A) (bag : G → List F) (keep : G → A → List F → Bool)
    (out : G → A → List F → T) (gs : List G) :
    (evaluate old bag keep out gs).length ≤ gs.length := by
  rw [having,List.length_map]
  exact List.filter_sublist.length_le

-- Each native SQL token span is a separate leaf. Applying disjoint edits in
-- reverse offset order keeps the text preceding each edit unchanged.
def render (choose : Nat → Option String) (xs : List (Nat × String)) :=
  xs.map (fun p => (choose p.1).getD p.2)

theorem frame (choose : Nat → Option String) (xs : List (Nat × String))
    (i : Nat) (w : i < xs.length) (h : choose xs[i].1 = none) :
    (render choose xs)[i]? = some xs[i].2 := by
  simp [render,List.getElem?_eq_getElem w,h]

theorem ranges (choose : Nat → Option String) (a b c : List (Nat × String))
    (before : ∀ x ∈ a, choose x.1 = none) (after : ∀ x ∈ c, choose x.1 = none) :
    render choose (a++b++c) = a.map Prod.snd ++ render choose b ++ c.map Prod.snd := by
  have keep (xs : List (Nat × String)) (h : ∀ x ∈ xs, choose x.1 = none) :
      render choose xs = xs.map Prod.snd := by
    apply List.map_congr_left
    intro x hx
    simp [h x hx]
  simp only [render,List.map_append] at *
  rw [keep a before, keep c after]

theorem mismatch :
    let w := [(1,0),(0,2)]
    ((w.any (fun x => x.1 == 1)) && (w.any (fun x => x.2 == 2))) ≠
      (w.any (fun x => x.1 == 1 && x.2 == 2)) := by decide

#print axioms member
#print axioms multiplicity
#print axioms noRepeat
#print axioms duplicateProgram
#print axioms sameRows
#print axioms having
#print axioms sameGrain
#print axioms frame
#print axioms ranges
#print axioms mismatch
end ScopedFacts
