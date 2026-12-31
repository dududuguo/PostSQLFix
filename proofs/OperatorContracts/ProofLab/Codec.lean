import Suite.Codec
import ProofLab.Patch
set_option autoImplicit false
namespace Suite.Lab.Codec

theorem nonempty : ∀ t, encode t ≠ [] := by
  intro t
  cases t <;> simp [encode]

theorem size : ∀ t, height t ≤ (encode t).length := by
  intro t
  induction t with
  | tip a =>
    simp [height, encode]
  | pair x y ihx ihy =>
    simp only [height, encode, List.length_cons, List.length_append]
    omega

theorem roundTrip : ∀ t n tail, height t ≤ n → parseTree n (encode t ++ tail) = some (t,tail) := by
  intro t
  induction t with
  | tip a =>
    intro n tail h
    cases n with
    | zero => simp [height] at h
    | succ _ => simp [encode, parseTree]
  | pair x y ihx ihy =>
    intro n tail h
    cases n with
    | zero => simp [height] at h
    | succ m =>
      simp only [height] at h
      have hx : height x ≤ m := by omega
      have hy : height y ≤ m := by omega
      simp only [encode, List.cons_append, List.append_assoc, parseTree]
      rw [ihx m (encode y ++ tail) hx]
      simp only [bind, Option.bind]
      rw [ihy m tail hy]
      rfl

theorem noInvention : ∀ n input t tail, parseTree n input = some (t,tail) →
    input = encode t ++ tail ∧ height t ≤ n := by
  intro n
  induction n with
  | zero =>
    intro input t tail h
    simp [parseTree] at h
  | succ m ih =>
    intro input t tail h
    cases input with
    | nil => simp [parseTree] at h
    | cons hd tl =>
      cases hd with
      | some a =>
        simp only [parseTree, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, by simp [height]⟩
      | none =>
        simp only [parseTree] at h
        cases h1 : parseTree m tl with
        | none =>
          rw [h1] at h
          cases h
        | some lu =>
          rcases lu with ⟨l, u⟩
          rw [h1] at h
          simp only [bind, Option.bind] at h
          cases h2 : parseTree m u with
          | none =>
            rw [h2] at h
            cases h
          | some rv =>
            rcases rv with ⟨r, v⟩
            rw [h2] at h
            simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rcases ih tl l u h1 with ⟨htl, hl⟩
            rcases ih u r v h2 with ⟨hu, hr⟩
            refine ⟨?_, ?_⟩
            · simp only [encode, List.cons_append, List.append_assoc, htl, hu]
            · simp only [height]
              omega

theorem canonical : ∀ n input t tail, parseTree n input = some (t,tail) ↔
    input = encode t ++ tail ∧ height t ≤ n := by
  intro n input t tail
  constructor
  · exact noInvention n input t tail
  · rintro ⟨rfl, h⟩
    exact roundTrip t n tail h

theorem unique : ∀ x y a b, encode x ++ a = encode y ++ b → x = y ∧ a = b := by
  intro x y a b h
  let n := max (height x) (height y)
  have hx : parseTree n (encode x ++ a) = some (x, a) := roundTrip x n a (Nat.le_max_left _ _)
  have hy : parseTree n (encode y ++ b) = some (y, b) := roundTrip y n b (Nat.le_max_right _ _)
  rw [h, hy] at hx
  exact Prod.mk.inj (Option.some.inj hx).symm

theorem injective : Function.Injective encode := by
  intro x y h
  have h' : encode x ++ [] = encode y ++ [] := by simp [h]
  exact (unique x y [] [] h').1

theorem depthFailure : ∀ t n tail, n < height t → parseTree n (encode t ++ tail) = none := by
  intro t
  induction t with
  | tip a =>
    intro n tail h
    cases n with
    | zero => rfl
    | succ _ => simp [height] at h
  | pair x y ihx ihy =>
    intro n tail h
    cases n with
    | zero => rfl
    | succ m =>
      simp only [height] at h
      simp only [encode, List.cons_append, List.append_assoc, parseTree]
      by_cases hx : m < height x
      · rw [ihx m (encode y ++ tail) hx]
        rfl
      · have hx' : height x ≤ m := by omega
        have hy : m < height y := by omega
        rw [roundTrip x m (encode y ++ tail) hx']
        simp only [bind, Option.bind]
        rw [ihy m tail hy]

private theorem image_pair_other (l r : Tree) (s : String) (q : Addr)
    (h0 : s ≠ "0") (h1 : s ≠ "1") : image (.pair l r) (s :: q) = none := by
  unfold image
  split
  · rename_i heq
    cases heq
  · rename_i p heq
    exact absurd (List.cons.inj heq).1 h0
  · rename_i p heq
    exact absurd (List.cons.inj heq).1 h1
  · rfl

theorem addresses : ∀ t p, p ∈ paths t ↔ (image t p).isSome := by
  intro t
  induction t with
  | tip a =>
    intro p
    cases p <;> simp [paths, image]
  | pair l r ihl ihr =>
    intro p
    cases p with
    | nil => simp [paths, image]
    | cons s q =>
      by_cases h0 : s = "0"
      · subst h0
        simp [paths, image, ihl q]
      · by_cases h1 : s = "1"
        · subst h1
          simp [paths, image, ihr q]
        · rw [image_pair_other l r s q h0 h1]
          simp [paths, Ne.symm h0, Ne.symm h1]

theorem noAlias : ∀ t, (paths t).Nodup := by
  intro t
  induction t with
  | tip _ => simp [paths]
  | pair l r ihl ihr =>
    simp only [paths, List.nodup_cons]
    constructor
    · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and]
      exact ⟨fun _ _ => List.cons_ne_nil _ _, fun _ _ => List.cons_ne_nil _ _⟩
    · rw [List.nodup_append]
      refine ⟨ihl.map (fun _ _ h => (List.cons.inj h).2),
        ihr.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro a ha b hb hab
      rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
      have h01 : ("0" : String) = "1" := (List.cons.inj hab).1
      exact absurd h01 (by decide)

private theorem leaf_ne_fork (a : Atom) : leaf a ≠ fork := by
  intro h
  have htag : "leaf:" ++ a.tag = "pair" := congrArg Atom.tag h
  have hlen := congrArg String.length htag
  rw [String.length_append] at hlen
  have h1 : ("leaf:" : String).length = 5 := by decide
  have h2 : ("pair" : String).length = 4 := by decide
  omega

private theorem leaf_inj {a b : Atom} (h : leaf a = leaf b) : a = b := by
  cases a with
  | mk ta fa =>
    cases b with
    | mk tb fb =>
      simp only [leaf, Atom.mk.injEq] at h ⊢
      rcases h with ⟨htag, rfl⟩
      refine ⟨?_, rfl⟩
      have hlist := congrArg String.toList htag
      simp only [String.toList_append] at hlist
      exact String.toList_inj.mp (List.append_cancel_left hlist)

theorem extensional : Function.Injective image := by
  intro x
  induction x with
  | tip a =>
    intro y h
    cases y with
    | tip b =>
      have h0 := congrFun h []
      simp only [image, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h0
      exact congrArg Tree.tip (leaf_inj h0)
    | pair l r =>
      have h0 := congrFun h []
      simp only [image, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h0
      exact absurd h0 (leaf_ne_fork a)
  | pair l1 r1 ihl ihr =>
    intro y h
    cases y with
    | tip b =>
      have h0 := congrFun h []
      simp only [image, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h0
      exact absurd h0.symm (leaf_ne_fork b)
    | pair l2 r2 =>
      have hl : image l1 = image l2 := funext fun p => congrFun h ("0" :: p)
      have hr : image r1 = image r2 := funext fun p => congrFun h ("1" :: p)
      rw [ihl hl, ihr hr]

theorem exactDiff : ∀ x y p, p ∈ slots (diff x y) ↔ image x p ≠ image y p := by
  intro x y p
  unfold diff
  rw [Lab.Patch.deltaDomain]
  constructor
  · exact fun h => h.2
  · intro hne
    refine ⟨?_, hne⟩
    rw [List.mem_append, addresses, addresses]
    cases hx : image x p <;> cases hy : image y p
    · exact absurd (hx.trans hy.symm) hne
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

theorem replay : ∀ x y, patch (image x) (diff x y) = some (image y) := by
  intro x y
  unfold diff
  refine (Lab.Patch.deltaExact (image x) (image y) (paths x ++ paths y)).mpr ?_
  intro p hne
  exact ((Lab.Patch.deltaDomain (image x) (image y) (paths x ++ paths y) p).mp
    ((exactDiff x y p).mpr hne)).1

theorem diff_represents : ∀ x y, Represents (image x) (image y) (diff x y) := by
  intro x y
  exact (Lab.Patch.exact (image x) (image y) (diff x y)).mp (replay x y)

theorem finiteCheck : ∀ x y xs, matchesTree x y xs = true ↔ Represents (image x) (image y) xs := by
  intro x y xs
  unfold matchesTree
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hv, hall⟩
    apply (Lab.Patch.exact (image x) (image y) xs).mp
    unfold patch
    rw [if_pos hv]
    congr 1
    funext p
    by_cases hp : p ∈ paths x ++ paths y ++ slots xs
    · exact beq_iff_eq.mp (hall p hp)
    · simp only [List.mem_append, not_or] at hp
      rcases hp with ⟨⟨hpx, hpy⟩, hps⟩
      rw [Lab.Patch.applyAll_apply_not_mem (image x) xs p hps]
      have hx : image x p = none := by
        cases h : image x p with
        | none => rfl
        | some _ =>
          exfalso
          exact hpx ((addresses x p).mpr (by simp [h]))
      have hy : image y p = none := by
        cases h : image y p with
        | none => rfl
        | some _ =>
          exfalso
          exact hpy ((addresses y p).mpr (by simp [h]))
      rw [hx, hy]
  · intro hrep
    have hp : patch (image x) xs = some (image y) :=
      (Lab.Patch.exact (image x) (image y) xs).mpr hrep
    have hv : valid (image x) xs = true := by
      unfold patch at hp
      split at hp
      · assumption
      · cases hp
    have happ : applyAll (image x) xs = image y :=
      Lab.Patch.applyAll_eq_of_represents (image x) (image y) xs hrep
    exact ⟨hv, fun p _ => beq_iff_eq.mpr (congrFun happ p)⟩

theorem noGhost : ∀ x y xs, matchesTree x y xs = true → xs.Perm (diff x y) := by
  intro x y xs h
  exact Lab.Patch.unique (image x) (image y) xs (diff x y)
    ((finiteCheck x y xs).mp h) (diff_represents x y)

theorem roundTripEdit : ∀ x y z xs, matchesTree x y xs = true → matchesTree x z xs = true → y = z := by
  intro x y z xs hy hz
  have hy' := Lab.Patch.applyAll_eq_of_represents (image x) (image y) xs ((finiteCheck x y xs).mp hy)
  have hz' := Lab.Patch.applyAll_eq_of_represents (image x) (image z) xs ((finiteCheck x z xs).mp hz)
  exact extensional (hy'.symm.trans hz')

theorem net : ∀ a b c, (squash (image a) (diff a b) (diff b c)).Perm (diff a c) := by
  intro a b c
  have hcomp : patch (image a) (squash (image a) (diff a b) (diff b c)) = some (image c) :=
    Lab.Patch.compose (image a) (image b) (image c) (diff a b) (diff b c) (replay a b) (replay b c)
  exact Lab.Patch.unique (image a) (image c) _ _
    ((Lab.Patch.exact _ _ _).mp hcomp) (diff_represents a c)

theorem pairLocal : ∀ x y z p, p ∈ slots (diff (.pair x z) (.pair y z)) ↔
    ∃ q ∈ slots (diff x y), p = "0"::q := by
  intro x y z p
  rw [exactDiff]
  constructor
  · intro hne
    cases p with
    | nil => simp [image] at hne
    | cons s q =>
      by_cases h0 : s = "0"
      · subst h0
        refine ⟨q, (exactDiff x y q).mpr ?_, rfl⟩
        simpa [image] using hne
      · by_cases h1 : s = "1"
        · subst h1
          simp [image] at hne
        · exfalso
          rw [image_pair_other x z s q h0 h1, image_pair_other y z s q h0 h1] at hne
          exact hne rfl
  · rintro ⟨q, hq, rfl⟩
    exact (exactDiff x y q).mp hq

theorem targets : CodecTargets :=
  ⟨nonempty, size, roundTrip, noInvention, canonical, unique, injective, depthFailure,
    addresses, noAlias, extensional, exactDiff, replay, finiteCheck, noGhost, roundTripEdit,
    net, pairLocal⟩

end Suite.Lab.Codec
