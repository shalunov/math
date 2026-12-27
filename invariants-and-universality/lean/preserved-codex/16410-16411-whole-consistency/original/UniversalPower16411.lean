import MetricFamily16411

/-! Powers, weight, size and universality in the original ground.
The obstruction to a metrizable universal host needs no positive
existence theorem. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU16411
open IU16410 IU16411.Top
universe u
variable {M : ZFCModel.{u}} {H : GroupCode M} {t : M.obj}

/-- Being universal for the unrestricted class is incompatible with
first countability, even with no assumption that any host exists. -/
theorem no_metrizable_host (g : M.GCH) (met : MetrizableSIN H t)
    (w : WeightEq H t M.K) :
    ∃ P : GroupCode M, ∃ T, Power H P t T ∧ ¬ MetrizableSIN P T ∧
      ¬ ∃ f, Embedding P H f := by
  obtain ⟨P,T,p⟩ := powers M g H t met w
  have seq := M.ground_sequences g
  refine ⟨P,T,p,power_nonmetric p met.toGroupTopology w seq,?_⟩
  rintro ⟨f,hf,inj⟩
  exact (large_power p met.toGroupTopology w).2
    (ZFCModel.trans ⟨f,hf.1,inj⟩ (metrizable_closed_size met w.1 seq))

theorem universal_nonmetric (g : M.GCH) (w : WeightEq H t M.K)
    (all : ∀ G : GroupCode M, ∀ s, HausdorffSIN G s → WeightLE G s M.K →
      ∃ f, TopEmbedding G H s t f) : ¬ MetrizableSIN H t := by
  intro met
  obtain ⟨P,T,p,_,no⟩ := no_metrizable_host g met w
  obtain ⟨f,e⟩ := all P T p.space p.weight.1
  exact no ⟨f,e.1⟩

/-- Both hosts are retained, with the larger one the actual internal
power of the smaller one. -/
def UniversalPower (N : ZFCModel.{u}) : Prop :=
  ∃ H : GroupCode N, ∃ t, MetrizableSIN H t ∧ WeightEq H t N.K ∧
    (∀ G : GroupCode N, ∀ s, MetrizableSIN G s → WeightLE G s N.K →
      ∃ f, TopEmbedding G H s t f) ∧
    ∃ P : GroupCode N, ∃ T, Power H P t T ∧ N.AtMost (N.power N.K) P.carrier ∧
      ¬ MetrizableSIN P T ∧
      ∀ G : GroupCode N, ∀ s, HausdorffSIN G s → WeightLE G s N.K →
        ∃ f, TopEmbedding G P s T f

theorem power_from_metric (g : M.GCH) (h : MetrizableSINAtK M) : UniversalPower M := by
  obtain ⟨H,t,met,w,all⟩ := h
  obtain ⟨P,T,p⟩ := powers M g H t met w
  exact ⟨H,t,met,w,all,P,T,p,(large_power p met.toGroupTopology w).1,
    power_nonmetric p met.toGroupTopology w (M.ground_sequences g),
    fun _ _ => diagonal (factors M) p all⟩

theorem UniversalPower.universal (p : UniversalPower M) : AllSINAtK M := by
  obtain ⟨_,_,_,_,_,P,T,p,_,_,all⟩ := p
  exact ⟨P,T,p.space,p.weight,all⟩

/-- In a continuum model one small internal list of actual metric
groups tests all pairs of points of a given eligible SIN host. -/
theorem small_separating_family {N : ZFCModel.{0}} {G : GroupCode N} {s : N.obj}
    (cont : N.Equinum (N.power N.omega) N.K)
    (h : HausdorffSIN G s) (w : WeightLE G s N.K) :
    ∃ L : HostList N, SmallList L N.K ∧
      ∀ x y, N.mem x G.carrier → N.mem y G.carrier → x ≠ y →
        ∃ i, N.mem i L.index ∧ ∃ t d f, BiMetric (L.entry i) t d ∧
          WeightLE (L.entry i) t N.K ∧ Hom G (L.entry i) f ∧
          ContinuousOn N G.carrier s t f ∧ N.app f x ≠ N.app f y := by
  obtain ⟨L,size,each,sep⟩ := separating_metric_family h w
  refine ⟨L,⟨size,?_⟩,sep⟩
  intro i hi
  obtain ⟨t,_,b,v⟩ := each i hi
  exact metrizable_size N _ cont _ t b.sin v

end IU16411
