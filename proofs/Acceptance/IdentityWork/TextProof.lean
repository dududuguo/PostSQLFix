import IdentityWork.PublicationProof
import Text
set_option autoImplicit false
namespace P0.Work
open Spec Eval P0.Text

theorem observe_some {d : Driver} {r : Request} {z : Receipt} (h : Text.observe d r = some z) :
    d.parse d.original = some r.origin ∧ d.parse (textFor d r.point.tip) = some r.point.tip ∧
    d.observe (call d r) = some ⟨call d r,z.result⟩ := by
  unfold Text.observe at h
  simp only at h
  split at h
  · cases h
  · rename_i hc
    have hc : ¬(d.parse d.original ≠ some r.origin ∨
        d.parse (textFor d r.point.tip) ≠ some r.point.tip) := by simpa [call] using hc
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y,hy,h⟩ := h
    split at h
    · rename_i he
      cases h
      refine ⟨Classical.byContradiction fun h => hc (Or.inl h),
        Classical.byContradiction fun h => hc (Or.inr h),?_⟩
      rw [hy, ← eq_of_beq he]
    · cases h

theorem textFor_root (d : Driver) : textFor d (root d) = d.original := by simp [textFor]

theorem ticket_text {d : Driver} {xs : List Offer} {r : Receipt}
    (h : (run (context d) xs).ticket = some r) :
    d.parse d.original = some (root d) ∧
    d.parse (textFor d (tip (context d) xs)) = some (tip (context d) xs) ∧
    d.observe (call d (request (context d) (run (context d) xs).point)) =
      some ⟨call d (request (context d) (run (context d) xs).point),r.result⟩ :=
  observe_some ((fetch_iff _ _ _).1 ((good _ _).ticket r h).2.2.1).1

theorem output_iff (d : Driver) (xs : List Offer) : output d xs ≠ d.original ↔
    ∃ r, (run (context d) xs).ticket = some r := by
  constructor
  · intro h
    apply (publish_iff _ _).1
    intro hp
    apply h
    unfold output
    rw [hp]; exact textFor_root d
  · rintro ⟨r,h⟩ ho
    have hm := moved_tip ((good _ _).ticket r h).1
    obtain ⟨h1,h2,_⟩ := ticket_text h
    unfold output at ho
    rw [publish_ticket h] at ho
    rw [ho, h1] at h2
    exact hm (Option.some.inj h2).symm

theorem output_bytes {d : Driver} {xs : List Offer} (h : output d xs ≠ d.original) :
    output d xs = textFor d (tip (context d) xs) ∧
    output d xs = d.printSQL (tip (context d) xs) ∧
    d.parse (output d xs) = some (tip (context d) xs) := by
  obtain ⟨r,hr⟩ := (output_iff _ _).1 h
  have h1 : output d xs = textFor d (tip (context d) xs) := by
    unfold output; rw [publish_ticket hr]
  have hm : tip (context d) xs ≠ root d := moved_tip ((good _ _).ticket r hr).1
  exact ⟨h1,by rw [h1, textFor, if_neg hm],by rw [h1]; exact (ticket_text hr).2.1⟩

theorem text : Text.Targets where
  publication := by
    intro d xs h
    obtain ⟨r,hr⟩ := (output_iff _ _).1 h
    obtain ⟨ho,_,hp⟩ := output_bytes h
    obtain ⟨h1,h2,h3⟩ := ticket_text hr
    have hg := good (context d) xs
    obtain ⟨h4,h5,_⟩ := hg.ticket r hr
    have hsql : d.observe (call d (request (context d) (start (context d)).point)) =
        some ⟨call d (request (context d) (start (context d)).point),.sql⟩ := by
      obtain ⟨z,hz,he⟩ := (observed_iff _ _ _).1 (hg.sql h4)
      rw [← he]; exact (observe_some ((fetch_iff _ _ _).1 hz).1).2.2
    have hcall : call d (request (context d) (start (context d)).point) =
        ⟨⟨d.session,d.executor,d.snapshot,root d,⟨root d,[],0,0,0⟩⟩,d.original,d.original⟩ := by
      show (⟨_,_,textFor d (root d)⟩ : Call) = _
      rw [textFor_root]; rfl
    rw [hcall] at hsql
    obtain ⟨pre,a,rest,hx,i1,i2,i3,_,_,i6,i7,_,_,_,i11⟩ := issued _ xs r hr
    refine ⟨h1,hp,hsql,pre,a,rest,r.result,hx,i2,i1,i3,i7,i6,
      ((ticket_clean _ _).1 ⟨r,hr⟩).2,hg.supported h4,i11,?_⟩
    rw [ho]; exact h3
  outputIff := fun d xs => (output_iff d xs).trans (ticket_clean _ _)
  exactBytes := fun _ _ h => (output_bytes h).2
  mismatch := by
    intro d xs h
    apply Classical.byContradiction
    intro ho
    obtain ⟨_,h1,h2⟩ := output_bytes ho
    rw [h1] at h2; exact h h2
  unknownOriginal := by
    intro d xs h
    apply publication.entry
    intro ho
    obtain ⟨z,hz,_⟩ := (observed_iff _ _ _).1 ho
    have := (observe_some ((fetch_iff _ _ _).1 hz).1).1
    rw [h] at this; cases this
  collision := by
    intro d xs ys h he
    have h1 := (output_bytes h).2.2
    have h2 := (output_bytes (he ▸ h : output d ys ≠ d.original)).2.2
    rw [he, h2] at h1
    exact (Option.some.inj h1).symm
  noInventedReceipt := by
    intro d xs h
    apply Classical.byContradiction
    intro ho
    obtain ⟨r,hr⟩ := (output_iff _ _).1 ho
    obtain ⟨h1,h2⟩ := h _ _ (ticket_text hr).2.2
    rcases (success_iff _).1 ((good _ _).ticket r hr).2.2.2 with h | h
    · exact h1 h
    · exact h2 h
  echo := by
    intro d r y hy hn
    cases h : Text.observe d r with
    | none => rfl
    | some z =>
      have := (observe_some h).2.2
      rw [hy] at this; cases this; exact absurd rfl hn
  parserFailAtomic := by
    intro d xs a hc hp
    apply publication.atomic (context d) xs a hc
    intro hx
    obtain ⟨r,hr,_⟩ := (executed_iff _ _).1 hx
    exact hp (observe_some ((fetch_iff _ _ _).1 hr).1).2.1
end P0.Work
