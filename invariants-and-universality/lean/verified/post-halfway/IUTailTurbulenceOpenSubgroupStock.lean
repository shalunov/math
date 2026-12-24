import IUTSIContinuousOpponentStock
import IUTSINormalBasisStock
import IUMarkedOrbitAnalyticReaderStock

namespace InvariantsUniversality.MarkedFreeze.TailTurbulence
open Set Filter Function Topology TopologicalSpace MeasureTheory
open BorelCategory (sourceOrbit)
open NonarchimedeanTSI (sourceOrbit_graph_analytic countable_open_cosets)
open PolishOrbitObstruction (analytic_preimage_measurable)
open HKLColoring (graphOf)
open scoped Classical Topology
noncomputable section
universe u v w t

theorem openSubgroup_names_orbit
    {K : Type u} [Group K] [TopologicalSpace K] [PolishSpace K]
    [IsTopologicalGroup K] (V : OpenSubgroup K) {Y : Type v} [MulAction K Y] (y : Y) :
    ∃ c : ℕ→Y,∀ z,sourceOrbit K y z→∃ n,sourceOrbit V (c n) z := by
  let := upgradeIsCompletelyMetrizable K
  let : Countable (K⧸V.toSubgroup) := countable_open_cosets V.toSubgroup V.isOpen'
  obtain ⟨q,hq⟩ := exists_surjective_nat (K⧸V.toSubgroup)
  choose a ha using fun n=>QuotientGroup.mk_surjective (q n)
  refine ⟨fun n=>(a n)⁻¹ • y,?_⟩
  rintro _ ⟨k,rfl⟩
  obtain ⟨n,hn⟩ := hq (QuotientGroup.mk k⁻¹)
  have hh : (a n)⁻¹*k⁻¹∈V.toSubgroup :=
    QuotientGroup.eq.mp ((ha n).trans hn)
  have hk : k*a n∈V := by
    change k*a n∈V.toSubgroup
    simpa only [mul_inv_rev,inv_inv] using V.toSubgroup.inv_mem hh
  refine ⟨n,⟨k*a n,hk⟩,?_⟩
  change (k*a n) • (a n)⁻¹ • y=k • y
  rw [mul_smul,smul_inv_smul]

theorem analytic_openSubgroup_pair_orbit
    {K : Type u} [Group K] [TopologicalSpace K] [PolishSpace K] [IsTopologicalGroup K]
    (V : OpenSubgroup K) {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]
    [MulAction K Y] [ContinuousSMul K Y] :
    AnalyticSet (graphOf (sourceOrbit V : Setoid Y)) := by
  let : PolishSpace V := V.isOpen'.polishSpace
  let : ContinuousSMul V Y := ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  exact sourceOrbit_graph_analytic

variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
variable {K : Type t} [Group K] [TopologicalSpace K] [PolishSpace K] [IsTopologicalGroup K]
variable {X : Type w} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction K Y] [ContinuousSMul K Y]

theorem openSubgroup_pair_pullback_analytic (V : OpenSubgroup K) {f : X→Y} (mf : Measurable f) :
    AnalyticSet {p : X×(G×G) | sourceOrbit V (f (p.2.1 • p.1)) (f (p.2.2 • p.1))} :=
  analytic_preimage_measurable (analytic_openSubgroup_pair_orbit V)
    ((mf.comp (measurable_snd.fst.smul measurable_fst)).prodMk
      (mf.comp (measurable_snd.snd.smul measurable_fst)))

omit [Group G] in
theorem openSubgroup_one_orbit_pullback_analytic (V : OpenSubgroup K) {f : G→Y} (mf : Measurable f)
    (y : Y) : AnalyticSet {g : G | sourceOrbit V y (f g)} :=
  analytic_preimage_measurable (analytic_openSubgroup_pair_orbit V) (measurable_const.prodMk mf)

end
end InvariantsUniversality.MarkedFreeze.TailTurbulence

#print axioms InvariantsUniversality.MarkedFreeze.TailTurbulence.openSubgroup_names_orbit
#print axioms InvariantsUniversality.MarkedFreeze.TailTurbulence.openSubgroup_pair_pullback_analytic
