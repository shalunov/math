import IU822StrategyCode
import IU822Prec

/-!
Minimization for the characteristic real of an internal strategy. The marked
entries are ones. Primitive recursion converts these to zero tests before the
search, and every search trace is a graph in the model.
-/

namespace IU822Internal.StrategyCoding
open FirstOrder FirstOrder.Language Code Oracle
universe u
variable {M : Type u} [L.Structure M]

def indexTrace (f k l i y : M) : Prop :=
  mem i l ∧ ∃ p, pairCode k i p ∧ app f p y

def lookup (s k b : M) : Prop :=
  ∃ a, enc a k ∧ app s a b

def traceGraph (f k l q : M) : Prop :=
  ∃ i y, orderedPair q i y ∧ indexTrace f k l i y

def lookupGraph (s q : M) : Prop :=
  ∃ k b, orderedPair q k b ∧ lookup s k b

theorem dindexTrace {α : Type} (f k l i y : α) :
    Expressible (M := M) (fun valuation => indexTrace (valuation f) (valuation k) (valuation l) (valuation i) (valuation y)) :=
  dand (dmem i l) (dex (dand (dpairCode (.inl k) (.inl i) (.inr ())) (dapp (.inl f) (.inr ()) (.inl y))))

theorem dlookup {α : Type} (s k b : α) :
    Expressible (M := M) (fun valuation => lookup (valuation s) (valuation k) (valuation b)) :=
  dex (dand (denc (.inr ()) (.inl k)) (dapp (.inl s) (.inr ()) (.inl b)))

theorem dtraceGraph {α : Type} (f k l q : α) :
    Expressible (M := M) (fun valuation => traceGraph (valuation f) (valuation k) (valuation l) (valuation q)) :=
  dex (dex (dand (dorderedPair (.inl (.inl q)) (.inl (.inr ())) (.inr ())) (dindexTrace (.inl (.inl f)) (.inl (.inl k)) (.inl (.inl l)) (.inl (.inr ())) (.inr ()))))

theorem dlookupGraph {α : Type} (s q : α) :
    Expressible (M := M) (fun valuation => lookupGraph (valuation s) (valuation q)) :=
  dex (dex (dand (dorderedPair (.inl (.inl q)) (.inl (.inr ())) (.inr ())) (dlookup (.inl (.inl s)) (.inl (.inr ())) (.inr ()))))

private theorem bit_run (h : M ⊨ zf) {f g z p b : M}
    (hf : ∀ x u, app f x u ↔ nat x ∧ succ x u) (hg : ∀ x, nat x → app g x z)
    (hz : zero z) (hb : bit b) (hp : pairCode z b p) :
    ∃ y, nat y ∧ precRun f g p y ∧ (zero y ↔ ¬zero b) := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨o, ho⟩ := zf_succ h z
  have hzn := zero.nat h hz
  have hon := nat.succ h hzn ho
  have hfzo := (hf z o).mpr ⟨hzn, ho⟩
  have hzw := (hw.mem_iff _).mpr hzn
  have how := (hw.mem_iff _).mpr hon
  have hempty : graph z z w :=
    ⟨fun q hq => (hz q hq).elim, fun i hi => (hz i hi).elim⟩
  obtain ⟨t, ht, ht0, _⟩ := hempty.extend h ho how
  rcases hb with hb0 | ⟨e, he, hs⟩
  · have eb := zf_zero_unique h hb0 hz
    subst b
    exact ⟨o, hon, ⟨z, z, z, w, o, t, o, hp, hz, hw, ho, ht, hfzo, ht0, ht0,
      fun i hi => (hz i hi).elim⟩,
      fun hzero => (hzero z ho.self).elim, fun hzero => (hzero hz).elim⟩
  · have ee := zf_zero_unique h he hz
    subst e
    have eb := zf_succ_unique h hs ho
    subst b
    obtain ⟨d, hd⟩ := zf_succ h o
    obtain ⟨v, hv, hv1, keep⟩ := ht.extend h hd hzw
    obtain ⟨k, hk⟩ := pairCode_total h hzn hon
    obtain ⟨l, hl⟩ := pairCode_total h hzn hk.2.2.1
    refine ⟨z, hzn, ⟨z, o, z, w, d, v, o, hp, hz, hw, hd, hv, hfzo, keep _ _ ht0, hv1,
      fun i hi => ?_⟩, fun _ he' => he' z ho.self, fun _ => hz⟩
    rcases (ho i).mp hi with hm | rfl
    · exact (hz i hm).elim
    · exact ⟨o, o, i, k, l, ho, keep _ _ ht0, hv1, hk, hl, hg l hl.2.2.1⟩

/-- A total zero test on the characteristic real, including off-range
addresses. Its value is zero exactly at marked entries. -/
theorem strategyCode.zeroTest (h : M ⊨ zf) {s c : M} (hc : strategyCode s c) :
    ∃ t : M, recursiveIn t c ∧ partialGraph t ∧
      ∀ p, nat p → ∃ y, app t p y ∧ (zero y ↔ entry s p) := by
  obtain ⟨z, hz⟩ := zf_empty h
  have zer := const_computed h c (zero.nat h hz)
  obtain ⟨f, rf, pf, hf⟩ := succ_computed h c
  obtain ⟨g, rg, pg, hg⟩ := id zer
  have pairs := zer.pair h (oracle_computed h hc.2.1)
  obtain ⟨t, rt, pt, et⟩ := pairs.comp h (Oracle.prec_computed h rf rg pf pg)
  refine ⟨t, rt, pt, fun p hp => ?_⟩
  obtain ⟨b, hmark, _⟩ := marker_total h s hp
  have hcb := (hc.2.2 p b).mpr hmark
  obtain ⟨q, hq⟩ := pairCode_total h (zero.nat h hz)
    ((binary_partialGraph h hc.2.1).typed hcb).2
  obtain ⟨y, _, hrun, hzero⟩ :=
    bit_run h hf (fun x hx => (hg x z).mpr ⟨hx, rfl⟩) hz hmark.2.1 hq
  refine ⟨y, (et p y).mpr ⟨q, ⟨z, b, ⟨hp, rfl⟩, hcb, hq⟩, hrun⟩, ?_⟩
  exact hzero.trans ((not_congr hmark.2.2).trans not_not)

theorem lookup.typed {s k b : M} (hs : strategy s) (hr : lookup s k b) :
    nat k ∧ nat b := by
  obtain ⟨a, ha, hb⟩ := hr
  obtain ⟨_, _, hw, _, hg⟩ := hs
  exact ⟨ha.nat, (hw.mem_iff b).mp (app_typed hg hb).2⟩

theorem lookup.unique (h : M ⊨ zf) {s k b d : M} (hs : strategy s)
    (hr : lookup s k b) (ht : lookup s k d) : b = d := by
  obtain ⟨a, ha, hb⟩ := hr
  obtain ⟨x, hx, hd⟩ := ht
  obtain ⟨_, _, _, _, hg⟩ := hs
  have e := ha.inj h hx
  subst x
  exact app_unique hg hb hd

theorem entry_iff_lookup (h : M ⊨ zf) {s k b p : M} (hp : pairCode k b p) :
    entry s p ↔ lookup s k b := by
  constructor
  · rintro ⟨a, l, d, ha, hd, hq⟩
    obtain ⟨rfl, rfl⟩ := hp.inj h hq
    exact ⟨a, ha, hd⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, k, b, ha, hb, hp⟩

private theorem testAt (h : M ⊨ zf) {s t : M} (pt : partialGraph t)
    (ht : ∀ p, nat p → ∃ y, app t p y ∧ (zero y ↔ entry s p))
    {k b p u : M} (hp : pairCode k b p) (hu : app t p u) :
    zero u ↔ lookup s k b := by
  obtain ⟨v, hv, he⟩ := ht p hp.2.2.1
  have ev := pt.2 _ _ _ hu hv
  subst v
  exact he.trans (entry_iff_lookup h hp)

private theorem make_trace (h : M ⊨ zf) {s t : M} (pt : partialGraph t)
    (ht : ∀ p, nat p → ∃ y, app t p y ∧ (zero y ↔ entry s p)) {k l w : M}
    (hk : nat k) (hl : nat l) (hw : omega w) :
    ∃ f, graph f l w ∧ ∀ i u, app f i u ↔ indexTrace t k l i u := by
  have hd : (Set.univ : Set M).Definable₁ L {q | traceGraph t k l q} :=
    parameters (M := M) (n := 3) (k := 1)
      (dtraceGraph (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![t,k,l]
  have ht' : ∀ i u, indexTrace t k l i u → nat i ∧ nat u := by
    rintro i u ⟨_, p, hp, hu⟩
    exact ⟨hp.2.1, (pt.typed hu).2⟩
  have hu : ∀ i u v, indexTrace t k l i u → indexTrace t k l i v → u = v := by
    rintro i u v ⟨_, p, hp, hpu⟩ ⟨_, q, hq, hqv⟩
    have eq := hp.unique h hq
    subst q
    exact pt.2 p u v hpu hqv
  obtain ⟨f, pf, ef⟩ := make_graph h (indexTrace t k l) hd ht' hu
  refine ⟨f, ⟨?_, ?_⟩, ef⟩
  · intro q hq
    obtain ⟨i, u, _, hnu, hip⟩ := pf.1 q hq
    have hil := ((ef i u).mp ⟨q, hip, hq⟩).1
    exact ⟨i, u, hil, (hw.mem_iff u).mpr hnu, hip⟩
  · intro i hi
    obtain ⟨p, hp⟩ := pairCode_total h hk (hl.mem_nat h i hi)
    obtain ⟨u, hpu, _⟩ := ht p hp.2.2.1
    have hiu := (ef i u).mpr ⟨hi, p, hp, hpu⟩
    exact ⟨u, hiu, fun v hv => pf.2 i v u hv hiu⟩

theorem search_iff_lookup (h : M ⊨ zf) {s t : M} (hs : strategy s)
    (pt : partialGraph t)
    (ht : ∀ p, nat p → ∃ y, app t p y ∧ (zero y ↔ entry s p))
    (k b : M) : searchRun t k b ↔ lookup s k b := by
  constructor
  · rintro ⟨_, _, _, _, hl, _, gf, hz, hfb, htape, _⟩
    obtain ⟨p, v, hp, htv, hfv⟩ := htape b hl.self
    have ev := app_unique gf hfv hfb
    subst v
    exact (testAt h pt ht hp htv).mp hz
  · intro hr
    obtain ⟨hk, hb⟩ := hr.typed hs
    obtain ⟨w, hw⟩ := zf_omega h
    obtain ⟨l, hl⟩ := zf_succ h b
    obtain ⟨f, gf, ef⟩ := make_trace h pt ht hk (nat.succ h hb hl) hw
    obtain ⟨z, hfb, _⟩ := gf.2 b hl.self
    obtain ⟨_, p, hp, htz⟩ := (ef b z).mp hfb
    have hz := (testAt h pt ht hp htz).mpr hr
    refine ⟨l, w, f, z, hl, hw, gf, hz, hfb, ?_, ?_⟩
    · intro i hi
      obtain ⟨v, hv, _⟩ := gf.2 i hi
      obtain ⟨_, q, hq, htv⟩ := (ef i v).mp hv
      exact ⟨q, v, hq, htv, hv⟩
    · intro i hi hfz
      obtain ⟨_, q, hq, htz'⟩ := (ef i z).mp hfz
      have eq := lookup.unique h hs ((testAt h pt ht hq htz').mp hz) hr
      subst i
      exact zf_no_mem_self h _ hi

/-- The partial function has precisely the valid history codes as its domain.
Its graph is computed relative to the characteristic oracle of the strategy. -/
theorem strategyCode.computes_lookup (h : M ⊨ zf) {s c : M} (hc : strategyCode s c) :
    computes c (StrategyCoding.lookup s) := by
  obtain ⟨t, rt, pt, ht⟩ := hc.zeroTest h
  have hd : (Set.univ : Set M).Definable₁ L {q | lookupGraph s q} :=
    parameters (M := M) (n := 1) (k := 1)
      (dlookupGraph (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![s]
  obtain ⟨G, pg, eg⟩ := make_graph h (StrategyCoding.lookup s) hd
    (fun _ _ => lookup.typed hc.1) (fun _ _ _ => lookup.unique h hc.1)
  have hr : realizes G (searchRun t) :=
    ⟨pg, fun k b _ _ => (eg k b).trans (search_iff_lookup h hc.1 pt ht k b).symm⟩
  exact ⟨G, search_recursiveIn hr pt rt, pg, eg⟩

theorem lookup.app_iff (h : M ⊨ zf) {a k : M} (ha : enc a k) (s b : M) :
    lookup s k b ↔ app s a b := by
  refine ⟨?_, fun hb => ⟨a, ha, hb⟩⟩
  rintro ⟨x, hx, hb⟩
  exact hx.inj h ha ▸ hb

theorem strategyCode.lookup_graph (h : M ⊨ zf) {s c : M} (hc : strategyCode s c) :
    ∃ G : M, recursiveIn G c ∧ partialGraph G ∧
      (∀ k b, app G k b ↔ ∃ a, enc a k ∧ app s a b) ∧
      (∀ a k, enc a k → (∃! b, app G k b) ∧ (∀ b, app G k b ↔ app s a b)) ∧
      (∀ k, (¬∃ a, enc a k) → ∀ b, ¬app G k b) := by
  obtain ⟨G, rg, pg, eg⟩ := hc.computes_lookup h
  refine ⟨G, rg, pg, eg, ?_, ?_⟩
  · intro a k ha
    have eq : ∀ b, app G k b ↔ app s a b :=
      fun b => (eg k b).trans (lookup.app_iff h ha s b)
    obtain ⟨_, _, _, hd, gs⟩ := hc.1
    exact ⟨(existsUnique_congr eq).mpr (gs.2 a ((hd a).mpr ha.history)), eq⟩
  · intro k hk b hb
    obtain ⟨a, ha, _⟩ := (eg k b).mp hb
    exact hk ⟨a, ha⟩

end IU822Internal.StrategyCoding
