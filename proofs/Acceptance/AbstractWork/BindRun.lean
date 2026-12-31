import AbstractWork.BindLaws
import AbstractWork.Runtime
set_option autoImplicit false

namespace AbstractWork.Bind
open AC AbstractWork.Replay

section Congr
variable {Q A F : Type} [DecidableEq F]

theorem replay_congr (j : Job Q A) (e1 e2 : Services Q A F) (P : Q → Prop)
    (hc : e1.current = e2.current) (ha : ∀ q, e1.analyze q = e2.analyze q)
    (hl : e1.links = e2.links) (hx : e1.executed = e2.executed)
    (hP : ∀ q xs, e2.analyze q = some xs → P q)
    (he : ∀ q a, P q → P (j.target a) → e1.edit q a = e2.edit q a) :
    ∀ (rest : List A) (p : Point Q F) (old : List F), P p.here →
      replay j e1 p old rest = replay j e2 p old rest
  | [], _, _, _ => rfl
  | a :: rest, p, old, hp => by
    have ih := replay_congr j e1 e2 P hc ha hl hx hP he rest
    by_cases hs : j.k ≤ p.retries ∨ j.limit ≤ p.spent
    · rw [stop j e1 p old a rest hs, stop j e2 p old a rest hs]
    · have hk : p.retries < j.k := by omega
      have hm : p.spent < j.limit := by omega
      cases hcur : e2.current p a with
      | false =>
        rw [not_current j e1 p old a rest hk hm (by rw [hc]; exact hcur),
          not_current j e2 p old a rest hk hm hcur]
        exact ih (bump p) old hp
      | true =>
        have hcur1 : e1.current p a = true := by rw [hc]; exact hcur
        cases han : e2.analyze (j.target a) with
        | none =>
          rw [no_report j e1 p old a rest hk hm hcur1 (by rw [ha]; exact han),
            no_report j e2 p old a rest hk hm hcur han]
          exact ih (bump p) old hp
        | some reports =>
          have han1 : e1.analyze (j.target a) = some reports := by rw [ha]; exact han
          have hpt := hP _ _ han
          have hbad : bad e1 p old reports.eraseDups a = bad e2 p old reports.eraseDups a := by
            unfold bad
            rw [he _ _ hp hpt, hl]
          cases hb : bad e2 p old reports.eraseDups a with
          | true =>
            rw [rejected j e1 p old a rest hk hm hcur1 reports han1 (hbad.trans hb),
              rejected j e2 p old a rest hk hm hcur reports han hb]
            exact ih (bump p) old hp
          | false =>
            by_cases hne : reports = []
            · subst hne
              rw [finishes j e1 p old a rest hk hm hcur1 han1 (hbad.trans hb),
                finishes j e2 p old a rest hk hm hcur han hb, hx, ih (bump p) old hp]
            · rw [continues j e1 p old a rest hk hm hcur1 reports han1 (hbad.trans hb) hne,
                continues j e2 p old a rest hk hm hcur reports han hb hne]
              exact ih _ _ hpt

theorem monitor_congr (j : Job Q A) (e1 e2 : Services Q A F) (offers : List A)
    (hf : e1.failed = e2.failed) (ha : ∀ q, e1.analyze q = e2.analyze q)
    (hr : ∀ xs, e2.analyze j.root = some xs →
      replay j e1 ⟨j.root,[],0,0,0⟩ xs.eraseDups offers =
        replay j e2 ⟨j.root,[],0,0,0⟩ xs.eraseDups offers) :
    monitor j e1 offers = monitor j e2 offers := by
  unfold AC.monitor
  rw [hf, ha]
  cases hb : e2.failed
  · rfl
  · cases hx : e2.analyze j.root with
    | none => rfl
    | some xs => simp [hr xs hx]

end Congr

open AbstractAC AbstractAC.FirstBinding P0 P0.Spec

theorem sameDecision (d : AC.SQL.Driver) (xs : List Offer) : run d xs = AC.SQL.decideSQL d xs := by
  have hr := replay_congr (AC.SQL.job d) (AbstractAC.services (binding d)) (AC.SQL.services d)
    (Supported d.db) rfl (fun _ => rfl) rfl rfl
    (fun q _ h => (analyze_some d h).1)
    (fun q a hq ht => edit d q a hq ht)
  exact monitor_congr (AC.SQL.job d) _ _ xs rfl (fun _ => rfl)
    (fun ys h => hr xs _ _ (analyze_some d h).1)

theorem wins_iff (d : AC.SQL.Driver) (sql : String) : ∀ (rest : List Offer) (s : AC.Prefix Query),
    Supported d.db s.here →
    (AC.wins (AC.SQL.job d) (AbstractAC.meaning (binding d)) s rest sql ↔
      AC.wins (AC.SQL.job d) (AC.SQL.meaning d) s rest sql)
  | [], _, _ => Iff.rfl
  | a :: rest, s, hs => by
    have hp : AC.permitted (AC.SQL.job d) (AbstractAC.meaning (binding d)) s a ↔
        AC.permitted (AC.SQL.job d) (AC.SQL.meaning d) s a := by
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, (frame d s.here a hs h2).1 h3, h4, h5, h6⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, (frame d s.here a hs h2).2 h3, h4, h5, h6⟩
    have ih1 := wins_iff d sql rest (AC.miss s) hs
    have ih2 : AC.permitted (AC.SQL.job d) (AC.SQL.meaning d) s a →
        (AC.wins (AC.SQL.job d) (AbstractAC.meaning (binding d)) (AC.takeStep s a.target) rest sql ↔
          AC.wins (AC.SQL.job d) (AC.SQL.meaning d) (AC.takeStep s a.target) rest sql) :=
      fun h => wins_iff d sql rest _ h.2.1
    simp only [AC.wins]
    constructor
    · rintro ⟨hk, hl, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hk, hl, Or.inl ⟨hp.1 h1, h2, h3⟩⟩
      · exact ⟨hk, hl, Or.inr (Or.inl ⟨hp.1 h1, h2, (ih2 (hp.1 h1)).1 h3⟩)⟩
      · exact ⟨hk, hl, Or.inr (Or.inr ⟨fun h => h1 ⟨hp.2 h.1, h.2⟩, ih1.1 h2⟩)⟩
    · rintro ⟨hk, hl, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hk, hl, Or.inl ⟨hp.2 h1, h2, h3⟩⟩
      · exact ⟨hk, hl, Or.inr (Or.inl ⟨hp.2 h1, h2, (ih2 h1).2 h3⟩)⟩
      · exact ⟨hk, hl, Or.inr (Or.inr ⟨fun h => h1 ⟨hp.1 h.1, h.2⟩, ih1.2 h2⟩)⟩

theorem sameMeaning (d : AC.SQL.Driver) (xs : List Offer) (sql : String) :
    AC.Accept (AC.SQL.job d) (AbstractAC.meaning (binding d)) xs sql ↔ AC.SQL.Accepts d xs sql := by
  unfold AC.SQL.Accepts AC.Accept
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, (wins_iff d sql xs ⟨[], (AC.SQL.job d).root, 0, 0⟩ h2).1 h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, (wins_iff d sql xs ⟨[], (AC.SQL.job d).root, 0, 0⟩ h2).2 h4⟩

theorem firstInstance (d : AC.SQL.Driver) (xs : List Offer) (sql : String) :
    run d xs = some sql ↔ AC.SQL.Accepts d xs sql :=
  (AbstractWork.exactAcceptance Query Offer Fault Rule Place Value (binding d) (rules d)
    (adapter d) xs sql).trans (sameMeaning d xs sql)

end AbstractWork.Bind
