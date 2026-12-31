import Std
set_option autoImplicit false

/- Generic list facts used by the runtime and FirstBinding proofs. -/
namespace AbstractWork.Lists

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨?_, nodup_eraseDups _⟩
    simp [List.mem_eraseDups, List.mem_filter]
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem perm_of_nodup_of_mem {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁.Perm l₂ := by
  rw [List.perm_iff_count]
  intro a
  rw [h₁.count, h₂.count]
  by_cases ha : a ∈ l₁
  · simp [ha, (h a).1 ha]
  · have hb : a ∉ l₂ := fun hb => ha ((h a).2 hb)
    simp [ha, hb]

theorem subset_back {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ a ∈ l₁, a ∈ l₂) →
      l₁.length = l₂.length → ∀ a ∈ l₂, a ∈ l₁
  | [], l₂, _, _, _, hl, a, ha => by
    cases l₂ with
    | nil => simp at ha
    | cons _ _ => simp at hl
  | x :: t, l₂, h₁, h₂, hs, hl, a, ha => by
    have hx : x ∈ l₂ := hs x (by simp)
    have hn := List.nodup_cons.1 h₁
    have hlen : (l₂.erase x).length = l₂.length - 1 := List.length_erase_of_mem hx
    have hsub : ∀ b ∈ t, b ∈ l₂.erase x := by
      intro b hb
      rw [h₂.mem_erase_iff]
      refine ⟨?_, hs b (by simp [hb])⟩
      intro hbx
      subst hbx
      exact hn.1 hb
    have hl' : t.length = (l₂.erase x).length := by
      rw [hlen]
      simp only [List.length_cons] at hl
      omega
    have ih := subset_back t (l₂.erase x) hn.2 (h₂.erase x) hsub hl'
    by_cases hax : a = x
    · subst hax
      simp
    · have : a ∈ l₂.erase x := (h₂.mem_erase_iff).2 ⟨hax, ha⟩
      simp [ih a this]

end AbstractWork.Lists
