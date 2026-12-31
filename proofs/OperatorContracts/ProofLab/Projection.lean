import Suite.Projection
import ProofLab.Codec
import ProofLab.Boundary
set_option autoImplicit false
namespace Suite.Lab.Projection

private theorem zip_eq_map_iff {α β : Type} (g : α → β → α) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      ((∀ p ∈ xs.zip ys, g p.1 p.2 = p.1) ↔ xs = (xs.zip ys).map (fun p => g p.1 p.2))
  | [], [], _ => by simp
  | x :: xs, y :: ys, hlen => by
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.map_cons,
      List.cons.injEq, zip_eq_map_iff g xs ys hlen', eq_comm (a := x)]

private theorem slots_map_asWrite (es : List EditAt) :
    slots (es.map asWrite) = es.map EditAt.addr := by
  simp [slots, List.map_map, Function.comp_def, asWrite]

theorem injective : Function.Injective refCell := by
  intro r1 r2 h
  cases r1 with
  | mk role1 col1 =>
    cases r2 with
    | mk role2 col2 =>
      simp only [refCell, leaf, Option.some.injEq, Atom.mk.injEq, List.cons.injEq,
        and_true, true_and] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

private theorem asWrite_injective : Function.Injective asWrite := by
  intro x y h
  cases x with
  | mk ax cx =>
    cases y with
    | mk ay cy =>
      cases cx with
      | mk ox nx =>
        cases cy with
        | mk oy ny =>
          simp only [asWrite, Write.mk.injEq] at h
          rcases h with ⟨rfl, ho, hn⟩
          rw [injective ho, injective hn]

theorem slot : ∀ a b l, located a b l = true ↔ Located a b l := by
  intro a b l
  unfold located Located
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]

theorem exact : ∀ a b src es ls, attest a b src es ls = true ↔ Honest a b src es ls := by
  intro a b src es ls
  unfold attest Honest
  simp only [Bool.and_eq_true, Lab.Codec.finiteCheck, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq, slot]
  constructor
  · rintro ⟨⟨⟨⟨hrep, hsites⟩, hlen⟩, hsame⟩, hloc⟩
    have hzip : ∀ p ∈ src.links.zip ls, {p.2 with next := p.1.next} = p.1 := by
      intro p hp
      exact beq_iff_eq.mp (hsame p hp)
    have hmap : src.links = (src.links.zip ls).map (fun (l, m) => {m with next := l.next}) :=
      (zip_eq_map_iff (fun l m => {m with next := l.next}) src.links ls hlen).mp hzip
    exact ⟨hrep, hsites, hmap, hlen, hloc⟩
  · rintro ⟨hrep, hsites, hmap, hlen, hloc⟩
    have hzip : ∀ p ∈ src.links.zip ls, {p.2 with next := p.1.next} = p.1 :=
      (zip_eq_map_iff (fun l m => {m with next := l.next}) src.links ls hlen).mpr hmap
    refine ⟨⟨⟨⟨hrep, hsites⟩, hlen⟩, ?_⟩, hloc⟩
    intro p hp
    exact beq_iff_eq.mpr (hzip p hp)

theorem noOmission : ∀ a b src es ls, attest a b src es ls →
    ∀ p, image a p ≠ image b p ↔ ∃ x ∈ es, x.addr = p := by
  intro a b src es ls h p
  rcases ((exact a b src es ls).mp h).1 with ⟨_, hmem, hnot⟩
  constructor
  · intro hne
    have hp : p ∈ slots (es.map asWrite) := by
      by_contra hnp
      exact hne (hnot p hnp)
    rw [slots_map_asWrite] at hp
    exact List.mem_map.mp hp
  · rintro ⟨x, hx, rfl⟩
    rcases hmem (asWrite x) (List.mem_map_of_mem hx) with ⟨h1, h2, h3⟩
    change image a x.addr = refCell x.change.old at h1
    change image b x.addr = refCell x.change.next at h2
    rw [h1, h2]
    exact h3

theorem noForeign : ∀ a b src es ls, attest a b src es ls → ∀ p, p ∉ src.sites → image a p = image b p := by
  intro a b src es ls h p hp
  by_contra hne
  rcases (noOmission a b src es ls h p).mp hne with ⟨x, hx, rfl⟩
  exact hp (((exact a b src es ls).mp h).2.1 x hx)

theorem noFiction : ∀ a b src es ls, attest a b src es ls → ∀ x ∈ es,
    image a x.addr = refCell x.change.old ∧ image b x.addr = refCell x.change.next ∧
    x.change.old ≠ x.change.next := by
  intro a b src es ls h x hx
  rcases ((exact a b src es ls).mp h).1.2.1 (asWrite x) (List.mem_map_of_mem hx) with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, fun heq => h3 (congrArg refCell heq)⟩

theorem noDuplicateWrites : ∀ a b src es ls, attest a b src es ls → (es.map EditAt.addr).Nodup := by
  intro a b src es ls h
  have hnd : (slots (es.map asWrite)).Nodup := ((exact a b src es ls).mp h).1.1
  rwa [slots_map_asWrite] at hnd

theorem locationOrder : ∀ a b src es ls, attest a b src es ls → ∀ (i : Nat) l,
    src.links[i]? = some l → ∃ m, ls[i]? = some m ∧ sameSite l m = true ∧ Located a b m := by
  intro a b src es ls h i l hl
  rcases (exact a b src es ls).mp h with ⟨_, _, hmap, hlen, hloc⟩
  cases hm : ls[i]? with
  | none =>
    have hi : i < src.links.length := (List.getElem?_eq_some_iff.mp hl).1
    have hge : ls.length ≤ i := List.getElem?_eq_none_iff.mp hm
    omega
  | some m =>
    refine ⟨m, rfl, ?_, hloc m (List.mem_of_getElem? hm)⟩
    have hzip : (src.links.zip ls)[i]? = some (l, m) :=
      List.getElem?_zip_eq_some.mpr ⟨hl, hm⟩
    have hget : src.links[i]? =
        ((src.links.zip ls).map (fun (l, m) => {m with next := l.next}))[i]? :=
      congrArg (·[i]?) hmap
    rw [hl, List.getElem?_map, hzip] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    unfold sameSite
    exact beq_iff_eq.mpr hget.symm

private theorem link_eq_of_sameSite_located {a b : Tree} {l m1 m2 : Link}
    (hs1 : sameSite l m1 = true) (hs2 : sameSite l m2 = true)
    (hl1 : Located a b m1) (hl2 : Located a b m2) : m1 = m2 := by
  have heq1 : {m1 with next := l.next} = l := beq_iff_eq.mp hs1
  have heq2 : {m2 with next := l.next} = l := beq_iff_eq.mp hs2
  have heq : {m1 with next := l.next} = {m2 with next := l.next} := heq1.trans heq2.symm
  cases m1 with
  | mk blk1 ord1 la1 ra1 vis1 intr1 old1 next1 =>
    cases m2 with
    | mk blk2 ord2 la2 ra2 vis2 intr2 old2 next2 =>
      simp only [Link.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
      have hlhs : next1.lhs = next2.lhs :=
        injective (hl1.2.2.2.1.symm.trans hl2.2.2.2.1)
      have hrhs : next1.rhs = next2.rhs :=
        injective (hl1.2.2.2.2.symm.trans hl2.2.2.2.2)
      cases next1
      cases next2
      simp only at hlhs hrhs
      subst hlhs
      subst hrhs
      rfl

theorem unique : ∀ a b src es ls fs ms, attest a b src es ls → attest a b src fs ms →
    es.Perm fs ∧ ls = ms := by
  intro a b src es ls fs ms h1 h2
  have hhon1 : Honest a b src es ls := (exact a b src es ls).mp h1
  have hhon2 : Honest a b src fs ms := (exact a b src fs ms).mp h2
  constructor
  · have hperm : (es.map asWrite).Perm (fs.map asWrite) :=
      Lab.Patch.unique (image a) (image b) (es.map asWrite) (fs.map asWrite) hhon1.1 hhon2.1
    have hnd1 : es.Nodup := (noDuplicateWrites a b src es ls h1).of_map EditAt.addr
    have hnd2 : fs.Nodup := (noDuplicateWrites a b src fs ms h2).of_map EditAt.addr
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
    intro x
    rw [← List.mem_map_of_injective asWrite_injective,
        ← List.mem_map_of_injective asWrite_injective]
    exact hperm.mem_iff
  · apply List.ext_getElem?
    intro i
    cases hl : src.links[i]? with
    | none =>
      have hge : src.links.length ≤ i := List.getElem?_eq_none_iff.mp hl
      have h1none : ls[i]? = none := List.getElem?_eq_none_iff.mpr (hhon1.2.2.2.1 ▸ hge)
      have h2none : ms[i]? = none := List.getElem?_eq_none_iff.mpr (hhon2.2.2.2.1 ▸ hge)
      rw [h1none, h2none]
    | some l =>
      rcases locationOrder a b src es ls h1 i l hl with ⟨m1, hm1, hs1, hloc1⟩
      rcases locationOrder a b src fs ms h2 i l hl with ⟨m2, hm2, hs2, hloc2⟩
      rw [hm1, hm2, link_eq_of_sameSite_located hs1 hs2 hloc1 hloc2]

theorem replay : ∀ a b c src es ls ms, attest a b src es ls → attest a c src es ms → b = c := by
  intro a b c src es ls ms hb hc
  have hrb := Lab.Patch.applyAll_eq_of_represents (image a) (image b) (es.map asWrite)
    ((exact a b src es ls).mp hb).1
  have hrc := Lab.Patch.applyAll_eq_of_represents (image a) (image c) (es.map asWrite)
    ((exact a c src es ms).mp hc).1
  exact Lab.Codec.extensional (hrb.symm.trans hrc)

theorem equivalent : ∀ a b src es ls, screened a b src es ls = true ↔
    Honest a b src es ls ∧ Ordinary (packetOf src es ls) := by
  intro a b src es ls
  unfold screened
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none, exact, Lab.Boundary.exact]

theorem realEdits : ∀ a b src es ls, screened a b src es ls → ∀ x ∈ es,
    ¬ ValidRole src.level x.change.old ∧ ValidRole src.level x.change.next := by
  intro a b src es ls h x hx
  rcases (equivalent a b src es ls).mp h with ⟨hHon, hOrd⟩
  have hne : x.change.old ≠ x.change.next :=
    (noFiction a b src es ls ((exact a b src es ls).mpr hHon) x hx).2.2
  rcases hOrd.2 x.change (List.mem_map_of_mem hx) with heq | hvalid
  · exact absurd heq hne
  · exact hvalid

theorem noCollapse : ∀ a b src es ls, screened a b src es ls → ∀ l ∈ ls,
    l.old ≠ l.next → l.next.lhs.role ≠ l.next.rhs.role := by
  intro a b src es ls h l hl hne
  rcases ((equivalent a b src es ls).mp h).2.1 l hl with heq | ⟨hconn, _⟩
  · exact absurd heq hne
  · exact hconn.2.2.1

theorem rejectGhost : ∀ a b src es ls, attest a b src es ls → es = [] → a = b := by
  intro a b src es ls h hes
  subst hes
  have hrep : Represents (image a) (image b) ([] : Script) :=
    ((exact a b src [] ls).mp h).1
  apply Lab.Codec.extensional
  funext p
  exact hrep.2.2 p (by simp [slots])

theorem targets : ProjectionTargets :=
  ⟨injective, slot, exact, noOmission, noForeign, noFiction, unique, locationOrder,
    noDuplicateWrites, replay, equivalent, realEdits, noCollapse, rejectGhost⟩

end Suite.Lab.Projection
