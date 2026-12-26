import IU822Blocks

/-!
Continuation of a category-game history. The auxiliary opponent replays the
given history up to its internal length and plays zero afterwards. Induction
on the internal length verifies agreement with the whole original history.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code Oracle StrategyCoding DiagProb JoinProof OpenRead
universe u
variable {M : Type u} [L.Structure M]

def owns (b i : M) : Prop :=
  ∃ k e, add k k e ∧ ((zero b ∧ e = i) ∨ (¬zero b ∧ succ e i))

def obeys (s b p n : M) : Prop :=
  ∀ i, mem i n → owns b i → ∃ q a, prefixOf p q i ∧ app s q a ∧ app p i a

def priorLegal (z i : M) : Prop := ∀ j, mem j i → blockLegal z j

def categoryWins (A s b : M) : Prop :=
  (zero b → ∀ z, baire z → followsI z s → categoryI A z) ∧
  (¬zero b → ∀ z, baire z → followsII z s → ¬ categoryI A z)

namespace Code
variable {α : Type}

theorem downs (b i : α) : Expressible (M := M) (fun v => owns (v b) (v i)) :=
  dex (dex (dand (dadd (.inl (.inr ())) (.inl (.inr ())) (.inr ()))
    (dor (dand (dzero (.inl (.inl b))) (deq (.inr ()) (.inl (.inl i))))
         (dand (dnot (dzero (.inl (.inl b)))) (dsucc (.inr ()) (.inl (.inl i)))))))

theorem dobeys (s b p n : α) :
    Expressible (M := M) (fun v => obeys (v s) (v b) (v p) (v n)) :=
  dall (dimp (dmem (.inr ()) (.inl n)) (dimp (downs (.inl b) (.inr ()))
    (dex (dex (dand (dprefixOf (.inl (.inl (.inl p))) (.inl (.inr ())) (.inl (.inl (.inr ()))))
      (dand (dapp (.inl (.inl (.inl s))) (.inl (.inr ())) (.inr ()))
            (dapp (.inl (.inl (.inl p))) (.inl (.inl (.inr ()))) (.inr ()))))))))

theorem dpriorLegal (z i : α) :
    Expressible (M := M) (fun v => priorLegal (v z) (v i)) :=
  dall (dimp (dmem (.inr ()) (.inl i)) (dblockLegal (.inl z) (.inr ())))

theorem dcategoryWins (A s b : α) :
    Expressible (M := M) (fun v => categoryWins (v A) (v s) (v b)) :=
  dand (dimp (dzero b) (dall (dimp (dbaire (.inr ()))
    (dimp (dfollowsI (.inr ()) (.inl s)) (dcategoryI (.inl A) (.inr ()))))))
    (dimp (dnot (dzero b)) (dall (dimp (dbaire (.inr ()))
      (dimp (dfollowsII (.inr ()) (.inl s)) (dnot (dcategoryI (.inl A) (.inr ())))))))

end Code

namespace Continue

def replay (p n q a : M) : Prop :=
  ∃ i, history q i ∧ ((mem i n ∧ app p i a) ∨ (¬mem i n ∧ zero a))

theorem dreplay {α : Type} (p n q a : α) :
    Expressible (M := M) (fun v => replay (v p) (v n) (v q) (v a)) :=
  dex (dand (dhistory (.inl q) (.inr ()))
    (dor (dand (dmem (.inr ()) (.inl n)) (dapp (.inl p) (.inr ()) (.inl a)))
      (dand (dnot (dmem (.inr ()) (.inl n))) (dzero (.inl a)))))

theorem dreplayPair {α : Type} (p n q r : α) :
    Expressible (M := M) (fun v => ∃ a, orderedPair (v r) (v q) a ∧ replay (v p) (v n) (v q) a) :=
  dex (dand (dorderedPair (.inl r) (.inl q) (.inr ()))
    (dreplay (.inl p) (.inl n) (.inl q) (.inr ())))

theorem replay_iff (h : M ⊨ zf) {q i : M} (hq : history q i) (p n a : M) :
    replay p n q a ↔ ((mem i n ∧ app p i a) ∨ (¬mem i n ∧ zero a)) := by
  refine ⟨?_, fun h' => ⟨i, hq, h'⟩⟩
  rintro ⟨j, hj, hr⟩
  exact history_length h hj hq ▸ hr

theorem opponent (h : M ⊨ zf) {p n : M} (hp : history p n) :
    ∃ t, strategy t ∧ ∀ q i a, history q i → mem i n → app t q a → app p i a := by
  obtain ⟨w, hw, _, gp⟩ := hp
  obtain ⟨D, hD⟩ := zf_historyCarrier h
  have hd : (Set.univ : Set M).Definable₂ L
      {u | ∃ a, orderedPair u.2 u.1 a ∧ replay p n u.1 a} :=
    parameters (M := M) (n := 2) (k := 2)
      (dreplayPair (α := Fin 2 ⊕ Fin 2) (.inl 0) (.inl 1) (.inr 0) (.inr 1)) ![p,n]
  have hf : ∀ q, mem q D → ∃! a, replay p n q a := by
    intro q hq
    obtain ⟨i, hi⟩ := (hD q).mp hq
    apply (existsUnique_congr (replay_iff h hi p n)).mpr
    by_cases hm : mem i n
    · obtain ⟨a, ha, hu⟩ := gp.2 i hm
      exact ⟨a, .inl ⟨hm, ha⟩, fun b hb =>
        hb.elim (fun hb' => hu b hb'.2) (fun hb' => (hb'.1 hm).elim)⟩
    · obtain ⟨o, ho⟩ := zf_empty h
      exact ⟨o, .inr ⟨hm, ho⟩, fun _ hb =>
        hb.elim (fun hb' => (hm hb'.1).elim) (fun hb' => zf_zero_unique h hb'.2 ho)⟩
  obtain ⟨t, gt, et⟩ := CodeChoice.replaceGraph h D w (replay p n) hd hf (by
    rintro _ _ _ ⟨_, _, ha | ha⟩
    · exact (app_typed gp ha.2).2
    · exact hw.1.mem_zero h ha.2)
  refine ⟨t, ⟨w, D, hw, hD, gt⟩, fun q i a hq hi ha => ?_⟩
  have hf' := (replay_iff h hq p n a).mp ((et q a ((hD q).mpr ⟨i,hq⟩)).mp ha)
  exact hf'.elim And.right (fun h' => (h'.1 hi).elim)

theorem on_turn (h : M ⊨ zf) {z b s i : M}
    (fi : zero b → followsI z s) (fii : ¬zero b → followsII z s)
    (ho : owns b i) : ∃ q a, prefixOf z q i ∧ app s q a ∧ app z i a := by
  obtain ⟨k, e, he, ⟨hb, rfl⟩ | ⟨hb, hs⟩⟩ := ho
  · obtain ⟨e', q, a, he', hq, ha⟩ := fi hb k he.nat.1
    have ee := zf_add_unique h he' he
    subst e'
    exact ⟨q, a, hq, ha⟩
  · obtain ⟨e', j, q, a, he', hj, hq, ha⟩ := fii hb k he.nat.1
    have ee := zf_add_unique h he' he
    subst e'
    have ej := zf_succ_unique h hj hs
    subst j
    exact ⟨q, a, hq, ha⟩

theorem off_turn (h : M ⊨ zf) {z b t i : M}
    (fi : ¬zero b → followsI z t) (fii : zero b → followsII z t)
    (hi : nat i) (ho : ¬owns b i) :
    ∃ q a, prefixOf z q i ∧ app t q a ∧ app z i a := by
  obtain ⟨k, ⟨e, he, rfl | hs⟩, _⟩ := position_unique h hi
  · have hb : ¬zero b := fun hz => ho ⟨k, _, he, .inl ⟨hz, rfl⟩⟩
    obtain ⟨e', q, a, he', hq, ha⟩ := fi hb k he.nat.1
    have ee := zf_add_unique h he' he
    subst e'
    exact ⟨q, a, hq, ha⟩
  · have hb : zero b := Classical.byContradiction fun hn => ho ⟨k, e, he, .inr ⟨hn, hs⟩⟩
    obtain ⟨e', j, q, a, he', hj, hq, ha⟩ := fii hb k he.nat.1
    have ee := zf_add_unique h he' he
    subst e'
    have ej := zf_succ_unique h hj hs
    subst j
    exact ⟨q, a, hq, ha⟩

end Continue

theorem zf_continue (h : M ⊨ zf) {s b p n : M} (hs : strategy s)
    (hp : history p n) (ho : obeys s b p n) :
    ∃ z, baire z ∧ prefixOf z p n ∧ (zero b → followsI z s) ∧ (¬zero b → followsII z s) := by
  obtain ⟨t, ht, hplay⟩ := Continue.opponent h hp
  have both : ∃ z, baire z ∧ (zero b → followsI z s) ∧ (¬zero b → followsII z s) ∧
      (¬zero b → followsI z t) ∧ (zero b → followsII z t) := by
    by_cases hb : zero b
    · obtain ⟨z, hz, h1, h2⟩ := zf_play h hs ht
      exact ⟨z, hz, fun _ => h1, fun hn => (hn hb).elim, fun hn => (hn hb).elim, fun _ => h2⟩
    · obtain ⟨z, hz, h1, h2⟩ := zf_play h ht hs
      exact ⟨z, hz, fun hy => (hb hy).elim, fun _ => h2, fun _ => h1, fun hy => (hb hy).elim⟩
  obtain ⟨z, hz, fi, fii, gi, gii⟩ := both
  refine ⟨z, hz, ⟨hp, ?_⟩, fi, fii⟩
  obtain ⟨w, hw, hn, gp⟩ := hp
  obtain ⟨_, _, gz⟩ := hz
  have hd : (Set.univ : Set M).Definable₁ L {i | sub i n → agrees p z i} :=
    parameters (M := M) (n := 3) (k := 1)
      (dimp (dsub (α := Fin 3 ⊕ Fin 1) (.inr 0) (.inl 2))
        (dagrees (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0))) ![p,z,n]
  refine zf_induction h hd ?_ ?_ n ((hw.mem_iff n).mp hn) (fun _ hi => hi)
  · exact fun e he _ j hj => (he j hj).elim
  intro i j hi ih hij hsub
  have ha : agrees p z i := ih (fun k hk => hsub k ((hij k).mpr (.inl hk)))
  have hin := hsub i hij.self
  intro k hk
  rcases (hij k).mp hk with hki | hki
  · exact ha k hki
  subst k
  have match_move : ∃ a, app p i a ∧ app z i a := by
    by_cases own : owns b i
    · obtain ⟨q, a, hq, hsa, hpa⟩ := ho i hin own
      obtain ⟨r, d, hr, hsd, hzd⟩ := Continue.on_turn h fi fii own
      have eq := CodeChoice.prefix_eq h ha hq hr
      subst r
      have ea := (hs.eval hq.1).unique hsd hsa
      exact ⟨a, hpa, ea ▸ hzd⟩
    · obtain ⟨q, a, hq, hta, hza⟩ := Continue.off_turn h gi gii hi own
      exact ⟨a, hplay q i a hq.1 hin hta, hza⟩
  obtain ⟨a, hpa, hza⟩ := match_move
  exact fun _ => ⟨fun hy => app_unique gp hpa hy ▸ hza,
    fun hy => app_unique gz hza hy ▸ hpa⟩

theorem blockAt.transfer {p z i q n a : M} (hp : blockAt p i q n a)
    (he : ∀ y, app p i y → app z i y) : blockAt z i q n a := by
  obtain ⟨hq, hm, hb, k, x, hk, hx, ha⟩ := hp
  exact ⟨hq, hm, hb, k, x, hk, hx, he x ha⟩

theorem blockLegal.transfer {p z i : M} (hp : blockLegal p i) (ha : agrees p z i)
    (he : ∀ y, app p i y → app z i y) : blockLegal z i := by
  obtain ⟨q, n, a, hq, hprev⟩ := hp
  refine ⟨q, n, a, hq.transfer he, fun j hj hji => ?_⟩
  obtain ⟨r, m, d, hr, hl⟩ := hprev j hj hji
  exact ⟨r, m, d, hr.transfer (fun y => (ha j hji.self y).mp), hl⟩

theorem priorLegal.transfer (h : M ⊨ zf) {p z i : M} (hp : priorLegal p i)
    (hi : nat i) (ha : agrees p z i) : priorLegal z i := by
  intro j hj
  exact (hp j hj).transfer (agrees_shorten ha (fun k hk => hi.transitive h j k hj hk))
    (fun y => (ha j hj y).mp)

theorem categoryWins.legal_on_play (h : M ⊨ zf) {A s b z i : M}
    (hw : categoryWins A s b) (hz : baire z) (fi : zero b → followsI z s)
    (fii : ¬zero b → followsII z s) (own : owns b i)
    (hp : priorLegal z i) : blockLegal z i := by
  obtain ⟨k, e, he, ⟨hb, rfl⟩ | ⟨hb, hsucc⟩⟩ := own
  · rcases hw.1 hb z hz (fi hb) with ⟨l, f, j, hf, hj, hprev, hbad⟩ | hleg
    · have hi := he.nat.2.2
      rcases compare_nat h hi (hf.nat.2.2.succ h hj) with hji | hji | hij
      · exact (hbad (hp j hji)).elim
      · subst j
        have eq := (position_unique h hi).unique (y₁ := l) (y₂ := k)
          ⟨f, hf, .inr hj⟩ ⟨_, he, .inl rfl⟩
        subst l
        have ef := zf_add_unique h hf he
        subst f
        exact (zf_no_mem_self h _ hj.self).elim
      · exact hprev _ hij
    · exact hleg.1 _ he.nat.2.2
  · exact Classical.byContradiction (fun hbad =>
      hw.2 hb z hz (fii hb) (.inl ⟨k, e, i, he, hsucc, hp, hbad⟩))

theorem categoryWins.legal_move (h : M ⊨ zf) {A s b p i a : M}
    (hw : categoryWins A s b) (hs : strategy s) (hp : history p i)
    (ho : obeys s b p i) (hl : priorLegal p i) (own : owns b i) (ha : app s p a) :
    ∃ q n d k, shortBits q n ∧ mem i n ∧ bit d ∧ enc q k ∧ pairCode k d a ∧
      ∀ j, nat j → succ j i → ∃ u m c, blockAt p j u m c ∧ longer u m q n := by
  obtain ⟨z, hz, hpz, fi, fii⟩ := zf_continue h hs hp ho
  have hi : nat i := by
    obtain ⟨w, hw', him, _⟩ := hp
    exact ⟨w, hw', him⟩
  have hlz := hw.legal_on_play h hz fi fii own (hl.transfer h hi hpz.2)
  obtain ⟨r, y, hr, hy, hzy⟩ := Continue.on_turn h fi fii own
  have er := CodeChoice.prefix_eq h (agrees_refl z i) hr hpz
  subst r
  have ey := (hs.eval hp).unique hy ha
  subst y
  obtain ⟨_, _, gz⟩ := hz
  obtain ⟨q, n, d, ⟨hq, hin, hd, k, x, hk, hx, hzx⟩, hprev⟩ := hlz
  have ex := app_unique gz hzx hzy
  subst x
  refine ⟨q, n, d, k, hq, hin, hd, hk, hx, fun j hj hji => ?_⟩
  obtain ⟨u, m, c, hu, hm⟩ := hprev j hj hji
  exact ⟨u, m, c, hu.transfer (fun v => (hpz.2 j hji.self v).mpr), hm⟩

/-- The legality certificate works in every extension playing that reply,
including an extension by just that one move. -/
theorem categoryWins.legal_next (h : M ⊨ zf) {A s b p i a : M}
    (hw : categoryWins A s b) (hs : strategy s) (hp : history p i)
    (ho : obeys s b p i) (hl : priorLegal p i) (own : owns b i) (ha : app s p a)
    {t : M} (hpt : prefixOf t p i) (hta : app t i a) : blockLegal t i := by
  obtain ⟨q, n, d, k, hq, hi, hd, hk, hpair, hprev⟩ := hw.legal_move h hs hp ho hl own ha
  refine ⟨q, n, d, ⟨hq, hi, hd, k, a, hk, hpair, hta⟩, fun j hj hji => ?_⟩
  obtain ⟨u, m, c, hu, hm⟩ := hprev j hj hji
  exact ⟨u, m, c, hu.transfer (fun v => (hpt.2 j hji.self v).mp), hm⟩

end IU822Internal
