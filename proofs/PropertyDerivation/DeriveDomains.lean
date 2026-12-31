import PropertyDerivation

/- Factor the common conjunction of per-use membership tests, without
   enumerating combinations of independent roles. The same key can occur
   many times. A single value must satisfy every use of that key. -/
set_option autoImplicit false
namespace PostSQLFix.Derivation.Sites
variable {K A : Type} [DecidableEq K] [DecidableEq A]
abbrev Facts (K A : Type) := List (K × List A)
def goal (facts : Facts K A) : Goal K A :=
  allOf facts (fun u => someOf u.2 (Goal.eq u.1))

def Meets (facts : Facts K A) (k : K) (a : A) :=
  ∀ u ∈ facts, u.1 = k → a ∈ u.2

def domain (s : Store K A) (can : Permit K A) (facts : Facts K A) (k : K) : List A :=
  let rows := (facts.filter (fun u => u.1 == k)).map Prod.snd
  let all := fun a => rows.all (fun xs => xs.contains a)
  if all (s k) then [] else
    (rows.headD []).filter (fun a => all a && can k a) |>.eraseDups

omit [DecidableEq K] [DecidableEq A] in
theorem forward (s : Store K A) (facts : Facts K A) :
    Holds s (goal facts) ↔ ∀ k, Meets facts k (s k) := by
  simp only [goal,holds_all,holds_some,Holds]
  constructor
  · intro h k u hu e
    obtain ⟨x,hx,rfl⟩ := h u hu
    exact e ▸ hx
  · intro h u hu; exact ⟨_,h _ u hu rfl,rfl⟩

theorem domain_iff (s : Store K A) (can : Permit K A) (facts : Facts K A) (k : K) (a : A) :
    a ∈ domain s can facts k ↔ ¬Meets facts k (s k) ∧ Meets facts k a ∧ can k a = true := by
  let rs := (facts.filter (fun u => u.1 == k)).map Prod.snd
  have all (v : A) : rs.all (fun xs => xs.contains v) = true ↔ Meets facts k v := by
    simp [rs,List.all_eq_true,Meets,imp_iff_not_or]
  unfold domain
  dsimp only
  split
  next h => simp [(all _).mp h]
  next h =>
    have miss := mt (all (s k)).mpr h
    have mem : rs.headD [] ∈ rs := by
      have nonempty : rs ≠ [] := fun e => miss ((all _).mp (by simp [e]))
      cases he : rs with
      | nil => exact False.elim (nonempty he)
      | cons => simp
    rw [List.mem_eraseDups,List.mem_filter,Bool.and_eq_true,and_iff_right miss]
    exact ⟨fun v => ⟨(all a).mp v.2.1,v.2.2⟩,fun v =>
      ⟨List.contains_iff_mem.mp ((List.all_eq_true.mp ((all a).mpr v.1)) _ mem),(all a).mpr v.1,v.2⟩⟩

theorem essential {s : Store K A} {can : Permit K A} {facts : Facts K A} {p : Row K A}
    (min : Minimal s can (goal facts) p) {e : Edit K A} (member : e ∈ p) :
    ¬Meets facts e.1 (s e.1) := by
  intro spare
  obtain ⟨⟨bad,ok,t,d,post⟩,small⟩ := min
  let t' := fun k => if k = e.1 then s k else t k
  have dm : Diff s t' (p.erase e) := by
    intro a
    rw [Finset.mem_erase,d a]
    have same := (d e).mp member
    by_cases h : a.1 = e.1
    · simp only [t',h]
      grind
    · simp [t',h,show a ≠ e by grind]
  have valid : Holds t' (goal facts) := by
    rw [forward] at post ⊢
    intro k
    by_cases h : k = e.1
    · subst k; simpa [t'] using spare
    · simpa [t',h] using post k
  exact small _ ⟨bad, fun _ hm => ok _ (Finset.mem_of_mem_erase hm),t',dm,valid⟩
    (Finset.erase_ssubset member)

/-- An old value on an already satisfied site is forced for minimality.
    At a failed site the post-state must instead choose a returned value. -/
def Product (s : Store K A) (can : Permit K A) (facts : Facts K A) (t : Store K A) :=
  ∀ k, (Meets facts k (s k) ∧ t k = s k) ∨ t k ∈ domain s can facts k

theorem product_exact (s : Store K A) (can : Permit K A) (facts : Facts K A) (p : Row K A) :
    p ∈ minimal (derive s can (goal facts)) ↔
      ¬Holds s (goal facts) ∧ ∃ t, Diff s t p ∧ Product s can facts t := by
  rw [minimal_exact]
  constructor
  · intro h
    obtain ⟨bad,ok,t,d,post⟩ := h.1
    refine ⟨bad,t,d,?_⟩
    rw [forward] at post
    intro k
    by_cases same : s k = t k
    · exact Or.inl ⟨same.symm ▸ post k,same.symm⟩
    have hm := (d (k,t k)).mpr ⟨rfl,same⟩
    exact Or.inr ((domain_iff ..).mpr ⟨essential h hm,post k,ok _ hm⟩)
  · rintro ⟨bad,t,d,prod⟩
    have needed (e : Edit K A) (hm : e ∈ p) :
        ¬Meets facts e.1 (s e.1) ∧ Meets facts e.1 e.2 ∧ can e.1 e.2 = true := by
      obtain ⟨eq,ne⟩ := (d e).mp hm
      rcases prod e.1 with ⟨_,same⟩|mem
      · exact False.elim (ne (same.symm.trans eq))
      · exact (domain_iff ..).mp (eq ▸ mem)
    have holds : Holds t (goal facts) := by
      rw [forward]
      intro k
      rcases prod k with ⟨ok,eq⟩|mem
      · rw [eq]; exact ok
      · exact ((domain_iff ..).mp mem).2.1
    refine ⟨⟨bad,fun e h => (needed e h).2.2,t,d,holds⟩,?_⟩
    rintro q ⟨_,_,u,du,post⟩ lt
    obtain ⟨e,hp,hq⟩ := Finset.not_subset.mp lt.2
    have ne : s e.1 ≠ u e.1 := by
      intro eq
      exact (needed e hp).1 (eq.symm ▸ (forward ..).mp post e.1)
    have inQ := (du (e.1,u e.1)).mpr ⟨rfl,ne⟩
    have eq : (e.1,u e.1) = e :=
      Prod.ext rfl (((d _).mp (lt.1 inQ)).1.symm.trans ((d e).mp hp).1)
    exact hq (eq ▸ inQ)

#check forward
#print axioms forward
#check domain_iff
#print axioms domain_iff
#check essential
#print axioms essential
#check product_exact
#print axioms product_exact

end PostSQLFix.Derivation.Sites
