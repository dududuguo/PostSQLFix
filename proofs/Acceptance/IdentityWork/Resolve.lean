import Origins
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem eligible_iff (x : Ref) (s : Source) : eligible x s = true ↔ mentions x s := by
  simp [eligible, mentions]

theorem eligible_false (x : Ref) (s : Source) : eligible x s = false ↔ ¬mentions x s := by
  rw [← eligible_iff]; simp

theorem mem_sites (q : Query) (x : Site) : x ∈ sites q ↔ Occurs q x := by
  constructor
  · intro h
    simp only [sites, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨b,i⟩,hb,y,hy,rfl⟩ := h
    exact ⟨b, List.mem_zipIdx_iff_getElem?.1 hb, hy⟩
  · rintro ⟨b,hb,hx⟩
    simp only [sites, List.mem_flatMap, List.mem_map]
    exact ⟨(b,x.reader), List.mem_zipIdx_iff_getElem?.2 hb, x.ref, hx, rfl⟩

/-- No declaration in the list is mentioned. -/
theorem filter_nil (x : Ref) (l : List Source) (k : Nat) :
    (l.zipIdx k).filter (fun p => eligible x p.1) = [] ↔ ∀ d ∈ l, ¬mentions x d := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    by_cases h : mentions x a
    · have h' := (eligible_iff x a).2 h
      simp [List.zipIdx_cons, h', h]
    · have h' := (eligible_false x a).2 h
      simp only [List.zipIdx_cons, List.filter_cons, h', Bool.false_eq_true, if_false, ih]
      simp [h]

theorem filter_single (x : Ref) (l : List Source) (k : Nat) (s : Source) (j : Nat) :
    (l.zipIdx k).filter (fun p => eligible x p.1) = [(s,j)] ↔
    ∃ left right, l = left ++ s :: right ∧ j = k + left.length ∧ mentions x s ∧
      ∀ d ∈ left ++ right, ¬mentions x d := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    by_cases h : mentions x a
    · have h' := (eligible_iff x a).2 h
      simp only [List.zipIdx_cons, List.filter_cons, h', if_true, List.cons.injEq, Prod.mk.injEq,
        filter_nil]
      constructor
      · rintro ⟨⟨rfl,rfl⟩,hl⟩
        exact ⟨[],l,rfl,rfl,h,by simpa using hl⟩
      · rintro ⟨left,right,he,hj,_,hn⟩
        cases left with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          exact ⟨⟨rfl,by simpa using hj.symm⟩,by simpa using hn⟩
        | cons c left =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl,_⟩ := he
          exact absurd h (hn a (by simp))
    · have h' := (eligible_false x a).2 h
      simp only [List.zipIdx_cons, List.filter_cons, h', Bool.false_eq_true, if_false, ih]
      constructor
      · rintro ⟨left,right,rfl,rfl,hs,hn⟩
        refine ⟨a::left,right,rfl,by simp; omega,hs,?_⟩
        intro d hd
        simp only [List.cons_append, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact h
        · exact hn d hd
      · rintro ⟨left,right,he,hj,hs,hn⟩
        cases left with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          exact absurd hs h
        | cons c left =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          refine ⟨left,right,rfl,by simp at hj; omega,hs,fun d hd => hn d ?_⟩
          simp only [List.cons_append, List.mem_cons]
          exact Or.inr hd

theorem ordinal_eq (left right : List Source) (s : Source) :
    (((left ++ s :: right).take left.length).filter fun d => d.table == s.table).length =
      (left.map Source.table).count s.table := by
  rw [List.take_left, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

def Closed (q : Query) (x : Ref) (i n : Nat) :=
  ∀ j b, i < j → j ≤ n → q[j]? = some b →
    b.correlated = true ∧ b.layers = [] ∧ ∀ d ∈ b.sources, ¬mentions x d

def Local (x : Ref) (b : Block) (h : Hit) :=
  ∃ left right, b.sources = left ++ h.source :: right ∧ h.offset = left.length ∧
    mentions x h.source ∧ (∀ d ∈ left ++ right, ¬mentions x d) ∧
    h.ordinal = (left.map Source.table).count h.source.table

theorem openOuter_iff (b : Block) : openOuter b = true ↔ b.correlated = true ∧ b.layers = [] := by
  simp [openOuter]

theorem seek_cons (x : Ref) (b : Block) (i : Nat) (fs : List Frame) (h : Hit) :
    seek x ((b,i)::fs) = some h ↔
      (h.owner = i ∧ Local x b h) ∨
      ((∀ d ∈ b.sources, ¬mentions x d) ∧ openOuter b = true ∧ seek x fs = some h) := by
  constructor
  · intro hs
    unfold seek at hs
    split at hs
    · rename_i he
      split at hs
      · exact Or.inr ⟨(filter_nil _ _ _).1 he, by assumption, hs⟩
      · cases hs
    · rename_i s j he
      cases hs
      obtain ⟨left,right,hl,hj,hm,hn⟩ := (filter_single _ _ _ _ _).1 he
      simp only [Nat.zero_add] at hj
      refine Or.inl ⟨rfl,left,right,hl,hj,hm,hn,?_⟩
      simp only [hl, hj]
      exact ordinal_eq left right s
    · cases hs
  · rintro (⟨rfl,left,right,hl,hj,hm,hn,ho⟩ | ⟨hn,ho,hs⟩)
    · have he := (filter_single x b.sources 0 h.source h.offset).2
        ⟨left,right,hl,by simpa using hj,hm,hn⟩
      unfold seek
      rw [he]
      simp only [hl, hj, ordinal_eq, ← ho]
      cases h; simp_all
    · have he := (filter_nil x b.sources 0).2 hn
      unfold seek
      rw [he]
      simp [ho, hs]

theorem chain_zero (q : Query) (b : Block) (h : q[0]? = some b) : chain q 0 = [(b,0)] := by
  cases q with
  | nil => simp at h
  | cons a q => simp at h; subst h; simp [chain, List.zipIdx_cons]

theorem chain_succ (q : Query) (n : Nat) (b : Block) (h : q[n+1]? = some b) :
    chain q (n+1) = (b,n+1) :: chain q n := by
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.1 h
  have h1 : n < q.length := by omega
  have h2 : q.zipIdx[n+1]? = some (b,n+1) := by simp [List.getElem?_zipIdx, h]
  simp only [chain, hlt, h1, if_true]
  rw [List.take_add_one (i := n+1), h2]
  simp

theorem seek_chain (q : Query) (x : Ref) (n : Nat) (hn : n < q.length) (h : Hit) :
    seek x (chain q n) = some h ↔
      ∃ b, q[h.owner]? = some b ∧ h.owner ≤ n ∧ Closed q x h.owner n ∧ Local x b h := by
  induction n with
  | zero =>
    obtain ⟨b,hb⟩ : ∃ b, q[0]? = some b := ⟨_, List.getElem?_eq_getElem hn⟩
    rw [chain_zero q b hb, seek_cons]
    constructor
    · rintro (⟨ho,hl⟩ | ⟨_,_,hs⟩)
      · exact ⟨b,by rw [ho]; exact hb,by omega,fun j b hj hj' => by omega,hl⟩
      · simp [seek] at hs
    · rintro ⟨c,hc,ho,_,hl⟩
      have ho : h.owner = 0 := by omega
      rw [ho, hb] at hc; cases hc
      exact Or.inl ⟨ho,hl⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ : ∃ b, q[n+1]? = some b := ⟨_, List.getElem?_eq_getElem hn⟩
    rw [chain_succ q n b hb, seek_cons, ih (by omega)]
    constructor
    · rintro (⟨ho,hl⟩ | ⟨hd,hop,c,hc,ho,hcl,hl⟩)
      · exact ⟨b,by rw [ho]; exact hb,by omega,fun j b hj hj' => by omega,hl⟩
      · refine ⟨c,hc,by omega,?_,hl⟩
        intro j e hj hj' he
        by_cases hjn : j = n+1
        · subst hjn; rw [hb] at he; cases he
          exact ⟨((openOuter_iff b).1 hop).1,((openOuter_iff b).1 hop).2,hd⟩
        · exact hcl j e hj (by omega) he
    · rintro ⟨c,hc,ho,hcl,hl⟩
      by_cases hon : h.owner = n+1
      · rw [hon, hb] at hc; cases hc
        exact Or.inl ⟨hon,hl⟩
      · obtain ⟨h1,h2,h3⟩ := hcl (n+1) b (by omega) (by omega) hb
        exact Or.inr ⟨h3,(openOuter_iff b).2 ⟨h1,h2⟩,c,hc,by omega,
          fun j e hj hj' he => hcl j e hj (by omega) he,hl⟩

theorem find_iff (q : Query) (x : Site) (h : Hit) :
    find q x = some h ↔ x.reader < q.length ∧ ∃ b, q[h.owner]? = some b ∧ h.owner ≤ x.reader ∧
      Closed q x.ref h.owner x.reader ∧ Local x.ref b h := by
  by_cases hn : x.reader < q.length
  · simp only [find, seek_chain q x.ref x.reader hn h, hn, true_and]
  · simp [find, chain, hn, seek]

theorem find_reads (q : Query) (x : Site) (h : Hit) (e : find q x = some h) :
    Reads q x (role x h) := by
  obtain ⟨hn,b,hb,ho,hc,left,right,hl,_,hm,hd,hk⟩ := (find_iff q x h).1 e
  exact ⟨b,h.owner,left,h.source,right,hb,⟨hn,ho,hc⟩,hl,hm,hd,by simp [role, hk]⟩

theorem referent_iff (q : Query) (x : Site) (r : Role) : referent q x = some r ↔ Reads q x r := by
  constructor
  · intro h
    simp only [referent, Option.map_eq_some_iff] at h
    obtain ⟨h,e,rfl⟩ := h
    exact find_reads q x h e
  · rintro ⟨b,i,left,s,right,hb,⟨hn,ho,hc⟩,hl,hm,hd,rfl⟩
    have := (find_iff q x ⟨i,left.length,s,(left.map Source.table).count s.table⟩).2
      ⟨hn,b,hb,ho,hc,left,right,hl,rfl,hm,hd,rfl⟩
    simp [referent, this, role]

theorem reads_unique (q : Query) (x : Site) (a b : Role) (h : Reads q x a) (k : Reads q x b) :
    a = b := by
  rw [← referent_iff] at h k
  rw [h] at k; exact Option.some.inj k

theorem broken_iff (db : Catalog) (q : Query) (x : Site) (f : Fault) :
    broken db q x = some f ↔ Reads q x f.role ∧ x.ref.field = f.field ∧ Missing db f.role f.field := by
  constructor
  · intro h
    simp only [broken, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r,hr,cols,hc,h⟩ := h
    split at h
    · cases h
    · rename_i hn
      cases h
      exact ⟨(referent_iff _ _ _).1 hr,rfl,cols,hc,by simpa using hn⟩
  · rintro ⟨hr,hf,cols,hc,hn⟩
    rw [← referent_iff] at hr
    rw [← hf] at hn
    simp only [broken, Option.bind_eq_bind, hr, Option.bind_some, hc]
    rw [if_neg (by simpa using hn), hf]

theorem at_iff (db : Catalog) (q : Query) (x : Site) (f : Fault) :
    At db q x f ↔ x ∈ sites q ∧ broken db q x = some f := by
  rw [mem_sites, broken_iff]; rfl

theorem at_unique {db : Catalog} {q : Query} {x : Site} {f g : Fault}
    (h : At db q x f) (k : At db q x g) : f = g := by
  rw [at_iff] at h k
  rw [h.2] at k; exact Option.some.inj k.2

theorem mem_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) : a ∈ l.eraseDups ↔ a ∈ l := by
  simp

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp, ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun b => !b == a) l
      simp only [List.length_cons] at hn
      omega

theorem mem_active (db : Catalog) (q : Query) (f : Fault) : f ∈ active db q ↔ Present db q f := by
  simp only [active, mem_eraseDups, List.mem_filterMap, Present, at_iff]

theorem active_nodup (db : Catalog) (q : Query) : (active db q).Nodup := nodup_eraseDups _

end P0.Work
