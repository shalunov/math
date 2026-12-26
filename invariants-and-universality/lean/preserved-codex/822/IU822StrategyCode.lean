import IU822Join
import IU822Decode
import IU822JoinLe

/-!
Strategy coding for the diagonal game. A history is folded by pairing from
zero, then paired with its length. Every graph and trace belongs to the model.
-/

namespace IU822Internal
open FirstOrder FirstOrder.Language Code Oracle
universe u
variable {M : Type u} [L.Structure M]

namespace StrategyCoding

def traceStep (a f k : M) : Prop :=
  ∀ i, mem i k → ∃ j u b v, succ i j ∧ app f i u ∧ app a i b ∧ pairCode u b v ∧ app f j v

def run (a k x : M) : Prop :=
  ∃ w e d f, omega w ∧ zero e ∧ graph f d w ∧ app f e e ∧ app f k x ∧ traceStep a f k

def exactRun (a k : M) : Prop :=
  ∃ w e d f x, omega w ∧ zero e ∧ succ k d ∧ graph f d w ∧
    app f e e ∧ app f k x ∧ traceStep a f k

def enc (a p : M) : Prop :=
  ∃ n x, history a n ∧ run a n x ∧ pairCode n x p

def entry (s p : M) : Prop :=
  ∃ a k b, enc a k ∧ app s a b ∧ pairCode k b p

def marker (s p b : M) : Prop :=
  nat p ∧ bit b ∧ (zero b ↔ ¬entry s p)

def strategyCode (s c : M) : Prop :=
  strategy s ∧ binary c ∧ ∀ p b, app c p b ↔ marker s p b

theorem dtraceStep {α : Type} (a f k : α) :
    Expressible (M := M) (fun valuation => traceStep (valuation a) (valuation f) (valuation k)) :=
  dall (dimp (dmem (.inr ()) (.inl k)) (dex (dex (dex (dex (dand (dsucc (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl f))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inl a))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inr ()))) (dand (dpairCode (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl (.inl (.inl f))))) (.inl (.inl (.inl (.inr ())))) (.inr ())))))))))))

theorem drun {α : Type} (a k x : α) :
    Expressible (M := M) (fun valuation => run (valuation a) (valuation k) (valuation x)) :=
  dex (dex (dex (dex (dand (domega (.inl (.inl (.inl (.inr ()))))) (dand (dzero (.inl (.inl (.inr ())))) (dand (dgraph (.inr ()) (.inl (.inr ())) (.inl (.inl (.inl (.inr ()))))) (dand (dapp (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inl (.inr ())))) (dand (dapp (.inr ()) (.inl (.inl (.inl (.inl k)))) (.inl (.inl (.inl (.inl x))))) (dtraceStep (.inl (.inl (.inl (.inl a)))) (.inr ()) (.inl (.inl (.inl (.inl k)))))))))))))

theorem dexactRun {α : Type} (a k : α) :
    Expressible (M := M) (fun valuation => exactRun (valuation a) (valuation k)) :=
  dex (dex (dex (dex (dex (dand (domega (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dzero (.inl (.inl (.inl (.inr ()))))) (dand (dsucc (.inl (.inl (.inl (.inl (.inl k))))) (.inl (.inl (.inr ())))) (dand (dgraph (.inl (.inr ())) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dapp (.inl (.inr ())) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inr ()))))) (dand (dapp (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl k))))) (.inr ())) (dtraceStep (.inl (.inl (.inl (.inl (.inl a))))) (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl k))))))))))))))))

theorem denc {α : Type} (a p : α) :
    Expressible (M := M) (fun valuation => enc (valuation a) (valuation p)) :=
  dex (dex (dand (dhistory (.inl (.inl a)) (.inl (.inr ()))) (dand (drun (.inl (.inl a)) (.inl (.inr ())) (.inr ())) (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl p))))))

theorem dentry {α : Type} (s p : α) :
    Expressible (M := M) (fun valuation => entry (valuation s) (valuation p)) :=
  dex (dex (dex (dand (denc (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl s))) (.inl (.inl (.inr ()))) (.inr ())) (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl p))))))))

theorem dmarker {α : Type} (s p b : α) :
    Expressible (M := M) (fun valuation => marker (valuation s) (valuation p) (valuation b)) :=
  dand (dnat p) (dand (dbit b) (diff (dzero b) (dnot (dentry s p))))

theorem dstrategyCode {α : Type} (s c : α) :
    Expressible (M := M) (fun valuation => strategyCode (valuation s) (valuation c)) :=
  dand (dstrategy s) (dand (dbinary c) (dall (dall (diff (dapp (.inl (.inl c)) (.inl (.inr ())) (.inr ())) (dmarker (.inl (.inl s)) (.inl (.inr ())) (.inr ()))))))


theorem marker_total (h : M ⊨ zf) (s : M) {p : M} (hp : nat p) :
    ∃! b, marker s p b := by
  obtain ⟨e, he⟩ := zf_empty h
  have exists_bit : ∃ b, marker s p b := by
    by_cases ht : entry s p
    · obtain ⟨o, ho⟩ := zf_succ h e
      exact ⟨o, hp, .inr ⟨e, he, ho⟩, fun h0 => (h0 e ho.self).elim, fun hn => (hn ht).elim⟩
    · exact ⟨e, hp, .inl he, fun _ => ht, fun _ => he⟩
  obtain ⟨b, hb⟩ := exists_bit
  exact ⟨b, hb, fun _ hc => bit.eq h hc.2.1 hb.2.1 (hc.2.2.trans hb.2.2.symm)⟩

private theorem d_marker_graph {α : Type} (s p : α) :
    Expressible (M := M) (fun v => ∃ i b, orderedPair (v p) i b ∧ marker (v s) i b) :=
  dex (dex (dand
    (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ()))
    (dmarker (.inl (.inl s)) (.inl (.inr ())) (.inr ()))))

theorem zf_strategyCode (h : M ⊨ zf) {s : M} (hs : strategy s) :
    ∃! c : M, strategyCode s c := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨t, ht⟩ := zf_isTwo h
  obtain ⟨D, hD⟩ := zf_productBound h w t
  have hdef : (Set.univ : Set M).Definable₁ L
      {p | ∃ i b, orderedPair p i b ∧ marker s i b} :=
    parameters (M := M) (n := 1) (k := 1)
      (d_marker_graph (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![s]
  obtain ⟨c, hc⟩ := zf_separation h D hdef
  have eq : ∀ i b, app c i b ↔ marker s i b := by
    refine fun i b => ⟨?_, ?_⟩
    · rintro ⟨p, hp, hpc⟩
      obtain ⟨j, a, hq, hr⟩ := ((hc p).mp hpc).2
      obtain ⟨rfl, rfl⟩ := orderedPair_inj hp hq
      exact hr
    · intro hr
      obtain ⟨p, hp⟩ := zf_orderedPair h i b
      exact ⟨p, hp, (hc p).mpr ⟨hD p i b ((hw.mem_iff i).mpr hr.1)
        ((ht b).mpr hr.2.1) hp, i, b, hp, hr⟩⟩
  have g : graph c w t := by
    constructor
    · intro p hp
      obtain ⟨i, b, hip, hr⟩ := ((hc p).mp hp).2
      exact ⟨i, b, (hw.mem_iff i).mpr hr.1, (ht b).mpr hr.2.1, hip⟩
    · intro i hi
      exact (existsUnique_congr (eq i)).mpr (marker_total h s ((hw.mem_iff i).mp hi))
  refine ⟨c, ⟨hs, ⟨w, t, hw, ht, g⟩, eq⟩, fun d hd => ?_⟩
  obtain ⟨_, _, _, _, gd⟩ := hd.2.1
  exact graph.ext h gd g (fun i b => (hd.2.2 i b).trans (eq i b).symm)

theorem history_length (h : M ⊨ zf) {a n m : M} (ha : history a n) (hb : history a m) :
    n = m := by
  obtain ⟨_, _, _, g⟩ := ha
  obtain ⟨_, _, _, g'⟩ := hb
  refine zf_extensionality h n m (fun i => ⟨?_, ?_⟩)
  · intro hi
    obtain ⟨_, hia, _⟩ := g.2 i hi
    exact (app_typed g' hia).1
  · intro hi
    obtain ⟨_, hia, _⟩ := g'.2 i hi
    exact (app_typed g hia).1

theorem run.nat {a k x : M} (hr : run a k x) : nat x := by
  obtain ⟨w, _, _, _, hw, _, hg, _, hx, _⟩ := hr
  exact (hw.mem_iff _).mp (app_typed hg hx).2

theorem run.zero_value (h : M ⊨ zf) {a k x : M} (hr : run a k x) (hk : zero k) : x = k := by
  obtain ⟨_, e, _, _, _, he, hg, h0, hx, _⟩ := hr
  have ez := zf_zero_unique h he hk
  subst e
  exact app_unique hg hx h0

theorem run.step (h : M ⊨ zf) {a k j x : M} (hr : run a j x) (hs : succ k j) :
    ∃ u b, run a k u ∧ app a k b ∧ pairCode u b x := by
  obtain ⟨w, e, d, f, hw, he, hg, h0, hx, ht⟩ := hr
  obtain ⟨l, u, b, y, hl, hu, hb, hp, hy⟩ := ht k hs.self
  have el := zf_succ_unique h hl hs
  subst l
  have ey := app_unique hg hy hx
  subst y
  exact ⟨u, b, ⟨w, e, d, f, hw, he, hg, h0, hu, fun i hi => ht i ((hs i).mpr (.inl hi))⟩,
    hb, hp⟩

private theorem d_run_exists {α : Type} (a k n : α) :
    Expressible (M := M) (fun v => sub (v k) (v n) → exactRun (v a) (v k)) :=
  dimp (dsub k n) (dexactRun a k)

private theorem d_run_unique {α : Type} (a k : α) :
    Expressible (M := M) (fun v => ∀ x y, run (v a) (v k) x → run (v a) (v k) y → x = y) :=
  dall (dall (dimp (drun (.inl (.inl a)) (.inl (.inl k)) (.inl (.inr ())))
    (dimp (drun (.inl (.inl a)) (.inl (.inl k)) (.inr ())) (deq (.inl (.inr ())) (.inr ())))))

private theorem d_run_inj {α : Type} (a b k : α) :
    Expressible (M := M) (fun v => ∀ x, run (v a) (v k) x → run (v b) (v k) x →
      ∀ i, mem i (v k) → ∀ u, app (v a) i u ↔ app (v b) i u) :=
  dall (dimp (drun (.inl a) (.inl k) (.inr ())) (dimp (drun (.inl b) (.inl k) (.inr ()))
    (dall (dimp (dmem (.inr ()) (.inl (.inl k)))
      (dall (diff (dapp (.inl (.inl (.inl a))) (.inl (.inr ())) (.inr ()))
        (dapp (.inl (.inl (.inl b))) (.inl (.inr ())) (.inr ()))))))))

theorem run_exists (h : M ⊨ zf) {a n : M} (ha : history a n) :
    ∃ x, run a n x := by
  obtain ⟨w, hw, hn, hg⟩ := ha
  let P : Set M := {k | sub k n → exactRun a k}
  have hd : (Set.univ : Set M).Definable₁ L P :=
    parameters (M := M) (n := 2) (k := 1)
      (d_run_exists (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inr 0) (.inl 1)) ![a, n]
  have hrun : exactRun a n := by
    refine zf_induction h hd ?_ ?_ n ((hw.mem_iff n).mp hn) (fun _ hi => hi)
    · intro e he _
      obtain ⟨d, hd⟩ := zf_succ h e
      have hempty : graph e e w :=
        ⟨fun p hp => (he p hp).elim, fun i hi => (he i hi).elim⟩
      obtain ⟨f, hf, hfe, _⟩ := hempty.extend h hd (hw.1.mem_zero h he)
      exact ⟨w, e, d, f, e, hw, he, hd, hf, hfe, hfe, fun i hi => (he i hi).elim⟩
    · intro k j _ ih hs hj
      obtain ⟨w', e, d, f, x, hw', he, hd', hf, hfe, hfx, ht⟩ :=
        ih (fun i hi => hj i ((hs i).mpr (.inl hi)))
      have ew := zf_omega_unique h hw' hw
      have ed := zf_succ_unique h hd' hs
      subst w' d
      obtain ⟨b, hb, _⟩ := hg.2 k (hj k hs.self)
      obtain ⟨p, hp⟩ := pairCode_total h ((hw.mem_iff x).mp (app_typed hf hfx).2)
        ((hw.mem_iff b).mp (app_typed hg hb).2)
      obtain ⟨l, hl⟩ := zf_succ h j
      obtain ⟨g, hg', hgp, keep⟩ := hf.extend h hl ((hw.mem_iff p).mpr hp.2.2.1)
      refine ⟨w, e, l, g, p, hw, he, hl, hg', keep _ _ hfe, hgp, fun i hi => ?_⟩
      rcases (hs i).mp hi with hik | rfl
      · obtain ⟨m, u, c, v, hm, hu, hc, hpair, hv⟩ := ht i hik
        exact ⟨m, u, c, v, hm, keep _ _ hu, hc, hpair, keep _ _ hv⟩
      · exact ⟨j, x, b, p, hs, keep _ _ hfx, hb, hp, hgp⟩
  obtain ⟨w', e, d, f, x, hw', he, _, hf, hfe, hfx, ht⟩ := hrun
  exact ⟨x, w', e, d, f, hw', he, hf, hfe, hfx, ht⟩

theorem run_unique (h : M ⊨ zf) {a n : M} (ha : history a n) :
    ∀ x y, run a n x → run a n y → x = y := by
  obtain ⟨w, hw, hn, hg⟩ := ha
  let P : Set M := {k | ∀ x y, run a k x → run a k y → x = y}
  have hd : (Set.univ : Set M).Definable₁ L P :=
    parameters (M := M) (n := 1) (k := 1)
      (d_run_unique (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![a]
  refine zf_induction h hd ?_ ?_ n ((hw.mem_iff n).mp hn)
  · intro e he x y hx hy
    exact (hx.zero_value h he).trans (hy.zero_value h he).symm
  · intro k j _ ih hs x y hx hy
    obtain ⟨u, b, hu, hb, hpx⟩ := hx.step h hs
    obtain ⟨v, c, hv, hc, hpy⟩ := hy.step h hs
    have eu : u = v := ih u v hu hv
    have eb := app_unique hg hb hc
    subst v c
    exact pairCode.unique h hpx hpy

theorem enc_total (h : M ⊨ zf) {a n : M} (ha : history a n) :
    ∃! p, enc a p := by
  obtain ⟨x, hx⟩ := run_exists h ha
  obtain ⟨w, hw, hn, _⟩ := id ha
  obtain ⟨p, hp⟩ := pairCode_total h ((hw.mem_iff n).mp hn) hx.nat
  refine ⟨p, ⟨n, x, ha, hx, hp⟩, ?_⟩
  rintro q ⟨m, y, hma, hy, hq⟩
  have en := history_length h ha hma
  subst m
  have ex := run_unique h ha x y hx hy
  subst y
  exact pairCode.unique h hq hp

/-- The histories form an internal subset of the powerset of a bound on
ordered pairs of naturals. -/
theorem zf_historyCarrier (h : M ⊨ zf) :
    ∃ D : M, ∀ a, mem a D ↔ ∃ n, history a n := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨C, hC⟩ := zf_productBound h w w
  obtain ⟨B, hB⟩ := zf_power h C
  have hd : (Set.univ : Set M).Definable₁ L {a | ∃ n, history a n} :=
    parameters (M := M) (n := 0) (k := 1)
      (dex (dhistory (Sum.inl (Sum.inr 0 : Fin 0 ⊕ Fin 1)) (Sum.inr ()))) Fin.elim0
  obtain ⟨D, hD⟩ := zf_separation h B hd
  refine ⟨D, fun a => (hD a).trans ⟨And.right, fun ha => ⟨?_, ha⟩⟩⟩
  obtain ⟨n, w', hw', hn, ga⟩ := ha
  have ew := zf_omega_unique h hw hw'
  subst w'
  refine (hB a).mpr (fun p hp => ?_)
  obtain ⟨i, b, hi, hb, hip⟩ := ga.1 p hp
  have hiw := ((hw.mem_iff _).mp hn).mem_nat h i hi
  exact hC p i b ((hw.mem_iff i).mpr hiw) hb hip

theorem enc.nat {a k : M} (he : enc a k) : nat k := by
  obtain ⟨_, _, _, _, hp⟩ := he
  exact hp.2.2.1

theorem enc.history {a k : M} (he : enc a k) : ∃ n, history a n := by
  obtain ⟨n, _, ha, _⟩ := he
  exact ⟨n, ha⟩

theorem zf_enc_graph (h : M ⊨ zf) :
    ∃ D w E : M, (∀ a, mem a D ↔ ∃ n, history a n) ∧ omega w ∧ graph E D w ∧
      ∀ a k, app E a k ↔ enc a k := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨D, hD⟩ := zf_historyCarrier h
  obtain ⟨B, hB⟩ := zf_productBound h D w
  have hd : (Set.univ : Set M).Definable₁ L {p | ∃ a k, orderedPair p a k ∧ enc a k} :=
    parameters (M := M) (n := 0) (k := 1)
      (dex (dex (dand (dorderedPair (Sum.inl (Sum.inl (Sum.inr 0 : Fin 0 ⊕ Fin 1)))
        (Sum.inl (Sum.inr ())) (Sum.inr ())) (denc (Sum.inl (Sum.inr ())) (Sum.inr ()))))) Fin.elim0
  obtain ⟨E, hE⟩ := zf_separation h B hd
  have eq : ∀ a k, app E a k ↔ enc a k := by
    refine fun a k => ⟨?_, ?_⟩
    · rintro ⟨p, hp, hpe⟩
      obtain ⟨a', k', hp', he⟩ := ((hE p).mp hpe).2
      obtain ⟨rfl, rfl⟩ := orderedPair_inj hp hp'
      exact he
    · intro he
      obtain ⟨p, hp⟩ := zf_orderedPair h a k
      exact ⟨p, hp, (hE p).mpr ⟨hB p a k ((hD a).mpr he.history)
        ((hw.mem_iff k).mpr he.nat) hp, a, k, hp, he⟩⟩
  refine ⟨D, w, E, hD, hw, ⟨?_, ?_⟩, eq⟩
  · intro p hp
    obtain ⟨a, k, hpa, he⟩ := ((hE p).mp hp).2
    exact ⟨a, k, (hD a).mpr he.history, (hw.mem_iff k).mpr he.nat, hpa⟩
  · intro a ha
    obtain ⟨n, hn⟩ := (hD a).mp ha
    exact (existsUnique_congr (eq a)).mpr (enc_total h hn)

theorem strategyCode.read_entry (h : M ⊨ zf) {s c p : M} (hc : strategyCode s c)
    (hp : nat p) : entry s p ↔ ∃ b, app c p b ∧ ¬zero b := by
  obtain ⟨b, hb, _⟩ := marker_total h s hp
  constructor
  · intro he
    exact ⟨b, (hc.2.2 p b).mpr hb, fun hz => hb.2.2.mp hz he⟩
  · rintro ⟨u, hu, hnu⟩
    by_contra he
    exact hnu (((hc.2.2 p u).mp hu).2.2.mpr he)

theorem run_inj (h : M ⊨ zf) {a b n x : M} (ha : history a n)
    (hb : history b n) (hu : run a n x) (hv : run b n x) : a = b := by
  obtain ⟨w, hw, hn, ga⟩ := ha
  obtain ⟨_, _, _, gb⟩ := hb
  let P : Set M := {k | ∀ z, run a k z → run b k z →
      ∀ i, mem i k → ∀ u, app a i u ↔ app b i u}
  have hd : (Set.univ : Set M).Definable₁ L P :=
    parameters (M := M) (n := 2) (k := 1)
      (d_run_inj (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![a,b]
  have hp : n ∈ P := by
    refine zf_induction h hd ?_ ?_ n ((hw.mem_iff n).mp hn)
    · exact fun e he _ _ _ i hi => (he i hi).elim
    · intro k j _ ih hs z hza hzb i hi u
      obtain ⟨v, r, hkv, hr, hpr⟩ := hza.step h hs
      obtain ⟨q, s, hkq, ht, hpt⟩ := hzb.step h hs
      obtain ⟨rfl, rfl⟩ := pairCode.inj h hpr hpt
      rcases (hs i).mp hi with hik | rfl
      · exact ih _ hkv hkq i hik u
      · exact ⟨fun hm => (app_unique ga hr hm) ▸ ht,
          fun hm => (app_unique gb ht hm) ▸ hr⟩
  refine graph.ext h ga gb (fun i u => ⟨?_, ?_⟩)
  · exact fun hm => (hp x hu hv i (app_typed ga hm).1 u).mp hm
  · exact fun hm => (hp x hu hv i (app_typed gb hm).1 u).mpr hm

theorem enc.inj (h : M ⊨ zf) {a b k : M} (ha : enc a k) (hb : enc b k) : a = b := by
  obtain ⟨n, x, hn, hx, hp⟩ := ha
  obtain ⟨m, y, hm, hy, hq⟩ := hb
  obtain ⟨rfl, rfl⟩ := pairCode.inj h hp hq
  exact run_inj h hn hm hx hy

theorem strategyCode.read (h : M ⊨ zf) {s c a k b p : M} (hc : strategyCode s c)
    (ha : enc a k) (hp : pairCode k b p) :
    app s a b ↔ ∃ u, app c p u ∧ ¬zero u := by
  rw [← hc.read_entry h hp.2.2.1]
  refine ⟨fun hb => ⟨a, k, b, ha, hb, hp⟩, ?_⟩
  rintro ⟨t, l, d, ht, htd, hq⟩
  obtain ⟨rfl, rfl⟩ := pairCode.inj h hp hq
  have e := ha.inj h ht
  subst t
  exact htd

theorem strategyCode.lookup (h : M ⊨ zf) {s c a k : M} (hc : strategyCode s c)
    (ha : enc a k) : ∃! b, ∃ p u, pairCode k b p ∧ app c p u ∧ ¬zero u := by
  obtain ⟨w, D, hw, hD, gs⟩ := hc.1
  obtain ⟨b, hb, huniq⟩ := gs.2 a ((hD a).mpr ha.history)
  obtain ⟨p, hp⟩ := pairCode_total h ha.nat ((hw.mem_iff _).mp (app_typed gs hb).2)
  obtain ⟨u, hu⟩ := (hc.read h ha hp).mp hb
  refine ⟨b, ⟨p, u, hp, hu⟩, ?_⟩
  rintro d ⟨q, v, hq, hv⟩
  exact huniq d ((hc.read h ha hq).mpr ⟨v, hv⟩)

theorem strategyCode.app_iff (h : M ⊨ zf) {s c : M} (hc : strategyCode s c) (a b : M) :
    app s a b ↔ ∃ k p u, enc a k ∧ pairCode k b p ∧ app c p u ∧ ¬zero u := by
  constructor
  · intro hb
    obtain ⟨w, D, hw, hD, gs⟩ := hc.1
    obtain ⟨ha, hbw⟩ := app_typed gs hb
    obtain ⟨n, hn⟩ := (hD a).mp ha
    obtain ⟨k, hk, _⟩ := enc_total h hn
    obtain ⟨p, hp⟩ := pairCode_total h hk.nat ((hw.mem_iff b).mp hbw)
    obtain ⟨u, hu⟩ := (hc.read h hk hp).mp hb
    exact ⟨k, p, u, hk, hp, hu⟩
  · rintro ⟨k, p, u, hk, hp, hu⟩
    exact (hc.read h hk hp).mpr ⟨u, hu⟩

theorem strategyCode.inj (h : M ⊨ zf) {s t c : M} (hs : strategyCode s c)
    (ht : strategyCode t c) : s = t := by
  obtain ⟨_, _, _, _, gs⟩ := hs.1
  obtain ⟨_, _, _, _, gt⟩ := ht.1
  exact graph.ext h gs gt (fun a b => (hs.app_iff h a b).trans (ht.app_iff h a b).symm)

end StrategyCoding
end IU822Internal
