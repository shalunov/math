import IU11122CutNames
import IU11121CutClosure

/-! Essential suprema in the internal probability algebra. Close under
finite unions inside the class of events where the given family is dense.
Ground choice selects one event at each attainable rational threshold.
All arithmetic, sequences, selections and unions are internal to V. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
variable {V : ZFCModel.{0}} {j x b μ D C p r q τ a d n f u e t w v Q : V.obj}

theorem measure_mono (pr : Probability V.toSets x b μ)
    (ma : V.mem a b) (md : V.mem d b) (s : V.sub a d) :
    V.sub (V.app μ a) (V.app μ d) := by
  obtain ⟨w,hw⟩ := difference V.laws d a
  have mw := pr.1.2.2.1 _ _ _ md ma hw
  have dis : Disjoint V.toSets a w := fun i h l => ((hw i).mp l).2 h
  have un : UnionOf V.toSets a w d := by
    intro i
    rw [hw i]
    exact ⟨fun m => or_iff_not_imp_left.mpr (fun l => ⟨m,l⟩),
      fun h => h.elim (s i) And.left⟩
  have cut := pr.2.2.1
  exact add_mono (cut _ ma) (zero_cut V) (cut _ ma) (cut _ ma) (cut _ mw) (cut _ md)
    (.inr (.inl ⟨rfl,rfl⟩)) (pr.2.2.2.2.2.1 _ _ _ ma mw dis un)
    (fun _ h => h) (fun _ h => (V.laws.empty_spec _ h).elim)

/-- Cancellation by testing every positive internal mesh size. -/
theorem cancel_mass (ca : Cut V.toSets a) (cd : Cut V.toSets d)
    (cw : Cut V.toSets w) (ad : Add V.toSets a d w) (s : V.sub w a) :
    d = V.empty := by
  have su : V.sub d V.empty := by
    apply reflect_sub cd (zero_cut V) 1
    intro m hm
    rw [idx_zero V hm (zero_cut V),zero_add]
    have l := idx_mono cw ca hm s
    have bnd : idx V a m + idx V d m ≤ idx V a m + 1 :=
      (sum_grid ca cd cw ad hm).1.trans (add_le_add_left l _)
    exact le_of_not_gt fun gt => (plus_strict gt (idx V a m)).not_ge bnd
  exact V.laws.ext _ _ fun i => ⟨su i,fun h => (V.laws.empty_spec i h).elim⟩

def Pool (V : ZFCModel.{0}) (b μ p D C : V.obj) : Prop :=
  ∀ a, V.mem a C ↔ V.mem a b ∧ V.sub a p ∧ Rich V b μ V.empty D a

theorem pool_exists (V : ZFCModel.{0}) (b μ p D : V.obj) : ∃ C, Pool V b μ p D C :=
  V.cut b (push p (push b (push μ (push V.empty (V.env D)))))
    (fun s => V.sub (s 0) (s 1) ∧ Rich V (s 2) (s 3) (s 4) (s 5) (s 0))
    ((ZFCModel.D.sub V 0 1).both (dRich V 2 3 4 5 0))

theorem pool_zero (pr : Probability V.toSets x b μ) (pool : Pool V b μ p D C) :
    V.mem V.empty C := by
  apply (pool _).mpr
  refine ⟨pr.1.2.2.1 _ _ _ pr.1.2.1 pr.1.2.1 ?_,
    fun i h => (V.laws.empty_spec _ h).elim,rich_empty pr⟩
  exact fun i => ⟨fun h => (V.laws.empty_spec _ h).elim,fun h => (h.2 h.1).elim⟩

theorem pool_cup (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (pool : Pool V b μ p D C) (a d t : V.obj) (h : V.mem a C) (l : V.mem d C)
    (un : UnionOf V.toSets a d t) : V.mem t C := by
  obtain ⟨ma,sa,ha⟩ := (pool _).mp h
  obtain ⟨md,sd,hd⟩ := (pool _).mp l
  obtain ⟨u,mu,hu⟩ := event_cup alg ma md
  have eq := V.laws.ext u t fun i => (hu i).trans (un i).symm
  exact (pool _).mpr ⟨eq ▸ mu,fun i m => ((un i).mp m).elim (sa i) (sd i),
    rich_binary pr ma ha hd un⟩

theorem threshold_selection (pr : Probability V.toSets x b μ)
    (pool : Pool V b μ p D C) (hq : V.Map q V.omega Q) :
    ∃ f, V.Map f V.omega C ∧ ∀ n, V.mem n V.omega →
      ∀ d, V.mem d C → V.mem (V.app q n) (V.app μ d) →
        V.mem (V.app q n) (V.app μ (V.app f n)) := by
  obtain ⟨_,mμ⟩ := pr.2.1
  obtain ⟨R,hR⟩ := V.relate V.omega C (push C (push μ (V.env q)))
    (fun s => ∀ z d t, V.atPair (s 4) (s 0) z → V.mem d (s 2) → V.atPair (s 3) d t →
      V.mem z t → ∃ v, V.atPair (s 3) (s 1) v ∧ V.mem z v) (by int16410)
  have total (n) (_hn : V.mem n V.omega) : ∃ a, V.mem a C ∧
      ∀ z d t, V.atPair q n z → V.mem d C → V.atPair μ d t →
        V.mem z t → ∃ v, V.atPair μ a v ∧ V.mem z v := by
    by_cases ex : ∃ d, V.mem d C ∧ V.mem (V.app q n) (V.app μ d)
    · obtain ⟨d,md,h⟩ := ex
      refine ⟨d,md,?_⟩
      intro z _ _ eq _ _ _
      rw [← map_at hq eq]
      exact ⟨_,(mμ.2 d ((pool d).mp md).1).2,h⟩
    · refine ⟨V.empty,pool_zero pr pool,?_⟩
      intro z d t eq md ed mt
      rw [← map_at hq eq,← map_at mμ ed] at mt
      exact (ex ⟨d,md,mt⟩).elim
  obtain ⟨f,mf,sel⟩ := select hR total
  refine ⟨f,mf,?_⟩
  intro n hn d md h
  obtain ⟨v,ev,mv⟩ := sel n hn _ _ _ (hq.2 _ hn).2 md (mμ.2 _ ((pool d).mp md).1).2 h
  have eq : V.app μ (V.app f n) = v := map_at mμ ev
  exact eq.symm ▸ mv


theorem pool_maximum (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (pool : Pool V b μ p D C) :
    ∃ e, V.mem e C ∧ ∀ d, V.mem d C → V.sub (V.app μ d) (V.app μ e) := by
  obtain ⟨Q,q,hq⟩ := ratio_codes V
  obtain ⟨f,mf,sel⟩ := threshold_selection pr pool hq.2.1
  have sub : V.sub C b := fun i h => ((pool i).mp h).1
  obtain ⟨e,me,un⟩ := union_event (V := V) pr.1 (map_widen mf sub)
  obtain ⟨g,mg,inc,pref⟩ := prefix_maps mf (pool_cup alg pr pool)
  have gu := prefix_un mf un pref
  have rich := rich_limit pr (map_widen mg sub) inc gu
    (fun n hn => ((pool _).mp (mg.2 n hn).1).2.2)
  have se : V.sub e p := by
    intro i hi
    obtain ⟨n,hn,h⟩ := (un _).mp hi
    exact ((pool _).mp (mf.2 _ hn).1).2.1 i h
  refine ⟨e,(pool _).mpr ⟨me,se,rich⟩,?_⟩
  intro d md z mz
  obtain ⟨n,hn,rfl⟩ := hq.hits (pr.2.2.1 _ (sub _ md)) mz
  exact measure_mono pr (sub _ (mf.2 _ hn).1) me
    (fun i h => (un i).mpr ⟨n,hn,h⟩) _ (sel n hn d md mz)

/-- Adding another pool event to a maximum adds only a null difference. -/
theorem pool_domination (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (pool : Pool V b μ p D C) (he : V.mem e C)
    (mx : ∀ d, V.mem d C → V.sub (V.app μ d) (V.app μ e)) (hv : V.mem v C) :
    Stronger V.toSets μ v e := by
  have me := ((pool e).mp he).1
  have mv := ((pool v).mp hv).1
  obtain ⟨w,mw,hw⟩ := event_cup alg me mv
  obtain ⟨t,ht⟩ := difference V.laws v e
  have mt := pr.1.2.2.1 _ _ _ mv me ht
  have dis : Disjoint V.toSets e t := fun i h l => ((ht i).mp l).2 h
  have un : UnionOf V.toSets e t w := by
    intro i
    rw [hw i,ht i]
    tauto
  have cut := pr.2.2.1
  exact ⟨t,ht,cancel_mass (cut _ me) (cut _ mt) (cut _ mw)
    (pr.2.2.2.2.2.1 _ _ _ me mt dis un) (mx w (pool_cup alg pr pool _ _ _ he hv hw))⟩

/-- An arbitrary internally coded downward family below p has a Boolean
join, represented by an event literally contained in p. -/
theorem exists_representative (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (hp : V.mem p b) (hD : Down V b μ D)
    (below : ∀ d, V.mem d D → Stronger V.toSets μ d p) :
    ∃ e, Representative V b μ V.empty p D e := by
  obtain ⟨C,pool⟩ := pool_exists V b μ p D
  obtain ⟨e,he,mx⟩ := pool_maximum alg pr pool
  obtain ⟨me,se,rich⟩ := (pool _).mp he
  refine ⟨e,me,se,rich,?_⟩
  intro d hd
  have md := (hD d hd).1.1
  obtain ⟨v,hv⟩ := intersection V.laws d p
  have mv := cap_event V.laws pr.1 md hp hv
  have rv : Rich V b μ V.empty D v := by
    intro a ma sa nz
    exact ⟨a,(hD _ hd).2 a ⟨ma,mt (null_iff pr ma).mpr nz⟩
      (agrees_sub V.laws pr (fun i h => ((hv i).mp (sa i h)).1)),fun _ h => h⟩
  have cv := (pool v).mpr ⟨mv,fun i h => ((hv i).mp h).2,rv⟩
  have ve := pool_domination alg pr pool he mx cv
  obtain ⟨l,dl,zl⟩ := below d hd
  have dv : Stronger V.toSets μ d v := by
    refine ⟨l,?_,zl⟩
    intro i
    rw [dl i,hv i]
    tauto
  obtain ⟨t,dt,zt⟩ := stronger_trans V.laws pr md mv me dv ve
  exact ⟨t,dt,(null_iff pr (pr.1.2.2.1 _ _ _ md me dt)).mpr zt⟩

end IU11122
