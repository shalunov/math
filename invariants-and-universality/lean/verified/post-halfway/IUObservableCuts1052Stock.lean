module

public import IUObservableAnalyticOrderStock
import all IUObservableAnalyticOrderStock
public import SharpRepairBound
public import ComputedObstruction
import Mathlib.Tactic.Linarith

public section
open Set Function Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.Transport.SharpRepair
open InvariantsUniversality.Transport.ComputedObstruction
open scoped ENNReal Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.ObservableOrder
set_option maxHeartbeats 6500000

structure ObservableCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) where
  law : Measure (X×Y)
  first : law.fst=μ
  second : law.snd=ν

instance observableCoupling_probability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] (p : ObservableCoupling μ ν) :
    IsProbabilityMeasure p.law := ⟨by rw [←Measure.fst_univ,p.first,measure_univ]⟩

def ObservableInfimum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (R : Set (X×Y)) : ℝ :=
  sInf (range fun p : ObservableCoupling μ ν=>p.law.real Rᶜ)

theorem observableCoupling_exists {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Nonempty (ObservableCoupling μ ν) := by
  obtain ⟨p,_,_,hp,hq⟩ := complete_subplan_by_physical_residual μ ν 0
    (by rw [Measure.fst_zero]; exact Measure.zero_le _) (by rw [Measure.snd_zero]; exact Measure.zero_le _)
  exact ⟨⟨p,hp,hq⟩⟩

theorem observableInfimum_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {R : Set (X×Y)} (p : ObservableCoupling μ ν) :
    ObservableInfimum μ ν R≤p.law.real Rᶜ := by
  change sInf (range fun q : ObservableCoupling μ ν=>q.law.real Rᶜ)≤_
  refine csInf_le ⟨0,?_⟩ (mem_range_self p)
  rintro _ ⟨q,rfl⟩
  exact measureReal_nonneg

section Fixed
variable {X Y : Type*}
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (R : Set (X×Y)) (hR : AnalyticSet R)

def observableSubplanCapacity : ℝ≥0∞ := ⨆ p : PhysicalFeasiblePlan μ ν R,p.law univ

omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [IsProbabilityMeasure ν] in
theorem observableSubplanCapacity_le_one : observableSubplanCapacity μ ν R≤1 := by
  refine iSup_le fun p=>?_
  simpa only [Measure.fst_univ,measure_univ] using p.first univ

include hR

omit [IsProbabilityMeasure ν] in
theorem observableCoupling_restrict_plan (p : ObservableCoupling μ ν) :
    ∃ q : PhysicalFeasiblePlan μ ν R,q.law univ=p.law R := by
  have hr := analytic_nullMeasurableSet p.law hR
  let q : PhysicalFeasiblePlan μ ν R :=
    ⟨p.law.restrict R,
      ((Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq p.first),
      ((Measure.map_mono Measure.restrict_le_self measurable_snd).trans_eq p.second),
      ae_restrict_mem₀ hr⟩
  exact ⟨q,by rw [show q.law=p.law.restrict R from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]⟩

omit [IsProbabilityMeasure ν] in
theorem observable_loss_complement (p : ObservableCoupling μ ν) :
    p.law.real Rᶜ=1-p.law.real R := by
  have h := measureReal_add_measureReal_compl₀ (analytic_nullMeasurableSet p.law hR)
  rw [probReal_univ] at h
  linarith

omit [IsProbabilityMeasure ν] in
theorem observable_coupling_loss_lower (p : ObservableCoupling μ ν) :
    1-(observableSubplanCapacity μ ν R).toReal ≤ p.law.real Rᶜ := by
  obtain ⟨q,hq⟩ := observableCoupling_restrict_plan μ ν R hR p
  have h : p.law R≤observableSubplanCapacity μ ν R :=
    (le_iSup (fun q : PhysicalFeasiblePlan μ ν R=>q.law univ) q).trans' hq.symm.le
  have ht := ENNReal.toReal_mono ((observableSubplanCapacity_le_one μ ν R).trans_lt ENNReal.one_lt_top).ne h
  rw [observable_loss_complement μ ν R hR p]
  exact sub_le_sub_left ht 1

theorem observable_infimum_eq_one_sub_capacity :
    ObservableInfimum μ ν R=1-(observableSubplanCapacity μ ν R).toReal := by
  let _ := observableCoupling_exists μ ν
  let s := ObservableInfimum μ ν R
  have hS : 1-(observableSubplanCapacity μ ν R).toReal≤s :=
    le_csInf (range_nonempty _) (by rintro _ ⟨p,rfl⟩; exact observable_coupling_loss_lower μ ν R hR p)
  have hs1 : s≤1 := by
    let p : ObservableCoupling μ ν := Classical.choice inferInstance
    exact (observableInfimum_le p).trans (by
      rw [observable_loss_complement μ ν R hR p]
      exact sub_le_self _ measureReal_nonneg)
  have hV : observableSubplanCapacity μ ν R≤ENNReal.ofReal (1-s) := by
    apply iSup_le
    intro p
    obtain ⟨P,_,hle,hPM,hPN⟩ := complete_subplan_by_physical_residual μ ν p.law p.first p.second
    let c : ObservableCoupling μ ν := ⟨P,hPM,hPN⟩
    have hp : p.law univ≤c.law R := by
      rw [←measure_congr (Filter.eventuallyEqSet_univ.2 p.carried)]
      exact hle R
    have hpc := ENNReal.toReal_mono (measure_ne_top c.law R) hp
    have hr := observableInfimum_le (R:=R) c
    rw [observable_loss_complement μ ν R hR c] at hr
    apply (ENNReal.toReal_le_toReal (measure_ne_top p.law _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hs1)]
    change p.law.real univ≤_
    change p.law.real univ≤c.law.real R at hpc
    linarith
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hs1)] at hh
  exact le_antisymm (by linarith) hS

/-- The final attainment clause concerns the original analytic event;
no measurable-set graph assumption or compatible-observation assumption
is used for attaining the physical infimum at finite depth. -/
theorem observable_infimum_attained_of_finite_depth
    (hd : physicalRepairDepth R≠⊤) :
    ∃ p : ObservableCoupling μ ν,p.law.real Rᶜ=ObservableInfimum μ ν R := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  let p₀ : PhysicalFeasiblePlan μ ν R :=
    ⟨0,by rw [Measure.fst_zero]; exact Measure.zero_le _,by rw [Measure.snd_zero]; exact Measure.zero_le _,by simp⟩
  obtain ⟨p,hp,_⟩ := physical_repair_attains_global_optimum hR (Classical.choice inferInstance)
    (Classical.choice inferInstance) p₀ hd
  obtain ⟨P,_,hle,hPM,hPN⟩ := complete_subplan_by_physical_residual μ ν p.law p.first p.second
  let c : ObservableCoupling μ ν := ⟨P,hPM,hPN⟩
  have hpR : p.law univ≤c.law R := by
    rw [←measure_congr (Filter.eventuallyEqSet_univ.2 p.carried)]
    exact hle R
  have hcR := ENNReal.toReal_mono (measure_ne_top c.law R) hpR
  change (p.law univ).toReal≤c.law.real R at hcR
  refine ⟨c,le_antisymm ?_ (observableInfimum_le c)⟩
  rw [observable_loss_complement μ ν R hR c,observable_infimum_eq_one_sub_capacity μ ν R hR]
  have he : p.law univ=observableSubplanCapacity μ ν R := hp
  rw [←he]
  exact sub_le_sub_left hcR 1

end Fixed
end InvariantsUniversality.InvariantChoice.ObservableOrder
end
#print axioms InvariantsUniversality.InvariantChoice.ObservableOrder.observable_infimum_eq_one_sub_capacity
#print axioms InvariantsUniversality.InvariantChoice.ObservableOrder.observable_infimum_attained_of_finite_depth



public section
open Set Function Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.Transport.SharpRepair
open scoped ENNReal Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.ObservableOrder
set_option maxHeartbeats 8500000

def AnalyticPresentedSet {T : Type*} [MeasurableSpace T] (W : Set T) : Prop :=
  W=∅ ∨ ∃ f : (ℕ→ℕ)→T,Measurable f ∧ range f=W

theorem analyticPresentedSet_exact {T : Type*} [TopologicalSpace T] [PolishSpace T]
    [MeasurableSpace T] [BorelSpace T] {W : Set T} :
    AnalyticPresentedSet W ↔ AnalyticSet W := by
  constructor
  · rintro (rfl|⟨f,hf,he⟩)
    · exact analyticSet_empty
    · rw [←he,←image_univ]
      exact MeasurableSet.univ.analyticSet_image hf
  · intro h
    rw [AnalyticSet] at h
    exact h.elim Or.inl fun ⟨f,hf,he⟩=>Or.inr ⟨f,hf.measurable,he⟩

def ObservableGap {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (p : X→Z) (q : Y→Z) (U : Set Z) : ℝ :=
  (μ.map p).real U - (ν.map q).real U

def ObservableFormula {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (R : Set (X×Y)) (Q : Z→Z→Prop) (p : X→Z) (q : Y→Z) : Prop :=
  ∀ (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    ∃ U : Set Z,MeasurableSet U ∧ IsOrderUpset Q U ∧ ObservableInfimum μ ν R=ObservableGap μ ν p q U ∧
      ∀ V : Set Z,MeasurableSet V→IsOrderUpset Q V→ObservableGap μ ν p q V≤ObservableGap μ ν p q U

theorem observableGap_le_original_infimum {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : Set (X×Y)} {Q : Z→Z→Prop} {p : X→Z} {q : Y→Z} (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ x y,(x,y)∈R→Q (p x) (q y)) {V : Set Z} (hV : MeasurableSet V) (hU : IsOrderUpset Q V) :
    ObservableGap μ ν p q V≤ObservableInfimum μ ν R := by
  let _ := observableCoupling_exists μ ν
  apply le_csInf (range_nonempty _)
  rintro _ ⟨P,rfl⟩
  let A : Set (X×Y) := Prod.fst ⁻¹' (p ⁻¹' V)
  let B : Set (X×Y) := Prod.snd ⁻¹' (q ⁻¹' V)
  have mB : MeasurableSet B := measurable_snd (hq hV)
  have hAB : A \ B⊆Rᶜ := by
    intro z hz hR
    exact hz.2 (hU hz.1 (hP z.1 z.2 hR))
  have eA : P.law.real A=(μ.map p).real V := by
    simp only [measureReal_def,Measure.map_apply hp hV,←P.first,Measure.fst_apply (hp hV),A]
  have eB : P.law.real B=(ν.map q).real V := by
    simp only [measureReal_def,Measure.map_apply hq hV,←P.second,Measure.snd_apply (hq hV),B]
  have hsplit := measureReal_sdiff_add_inter (μ:=P.law) (s:=A) mB
  have hc : P.law.real (A∩B)≤P.law.real B := measureReal_mono inter_subset_right
  have hh := measureReal_mono (μ:=P.law) hAB
  unfold ObservableGap
  rw [←eA,←eB]
  linarith

theorem reflected_observable_formula {X Y Z : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (R : Set (X×Y)) (hR : AnalyticSet R) (Q : Z→Z→Prop)
    (hQr : ∀ z,Q z z) (hQt : ∀ {x y z},Q x y→Q y z→Q x z)
    (hQ : AnalyticSet {p : Z×Z | Q p.1 p.2})
    (p : X→Z) (q : Y→Z) (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ x y,(x,y)∈R→Q (p x) (q y)) (hRef : ∀ x y,Q (p x) (q y)→(x,y)∈R) :
    ObservableFormula R Q p q := by
  intro μ ν _ _
  let v := observableSubplanCapacity μ ν R
  have hvt : v ≠ ∞ := ((observableSubplanCapacity_le_one μ ν R).trans_lt ENNReal.one_lt_top).ne
  have hv (a : Measure (X×Y)) [IsFiniteMeasure a] (hX : a.fst≤μ) (hY : a.snd≤ν)
      (hRa : ∀ᵐ z ∂a,z∈R) : a univ≤v :=
    le_iSup (fun b : PhysicalFeasiblePlan μ ν R=>b.law univ) ⟨a,hX,hY,hRa⟩
  obtain ⟨A,B,mA,mB,hCov,hcost⟩ := pointwise_strips_of_analytic_subplan_upper_bound μ ν R hR v hvt hv
  have hAB (x : Z) (hx : x∈p '' Aᶜ) (y : Z) (hy : y∈q '' Bᶜ) : ¬Q x y := by
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨w,hw,rfl⟩ := hy
    intro arrow
    rcases hCov (hRef u w arrow) with hh|hh
    · exact hu hh.1
    · exact hw hh.2
  obtain ⟨U,mU,hAu,hBu,hup⟩ := analytic_preorder_borel_upset_separator Q hQr hQt hQ
    (p '' Aᶜ) (q '' Bᶜ) (mA.compl.analyticSet_image hp) (mB.compl.analyticSet_image hq) hAB
  have hX : Aᶜ⊆p ⁻¹' U := fun x hx=>hAu ⟨x,hx,rfl⟩
  have hY : q ⁻¹' U⊆B := by
    intro y hy
    by_contra hn
    exact Set.disjoint_left.mp hBu hy ⟨y,hn,rfl⟩
  have hu : ObservableInfimum μ ν R≤ObservableGap μ ν p q U := by
    rw [observable_infimum_eq_one_sub_capacity μ ν R hR,ObservableGap,measureReal_def,measureReal_def,
      Measure.map_apply hp mU,Measure.map_apply hq mU]
    have costReal := ENNReal.toReal_mono hvt hcost
    rw [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top ν B)] at costReal
    have hx := measureReal_mono (μ:=μ) hX
    have hy := measureReal_mono (μ:=ν) hY
    rw [measureReal_compl mA,probReal_univ] at hx
    change μ.real A+ν.real B≤v.toReal at costReal
    change 1-v.toReal≤μ.real (p ⁻¹' U)-ν.real (q ⁻¹' U)
    linarith
  have ht := observableGap_le_original_infimum μ ν hp hq hP mU hup
  exact ⟨U,mU,hup,hu.antisymm ht,fun V mV hV=>
    (observableGap_le_original_infimum μ ν hp hq hP mV hV).trans hu⟩

theorem observableCoupling_dirac_loss_one {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (x : X) (y : Y) {R : Set (X×Y)} (hxy : (x,y)∉R) (P : ObservableCoupling (Measure.dirac x) (Measure.dirac y)) :
    P.law.real Rᶜ=1 := by
  let A : Set (X×Y) := Prod.fst ⁻¹' ({x} : Set X)ᶜ
  let B : Set (X×Y) := Prod.snd ⁻¹' ({y} : Set Y)ᶜ
  have hA : P.law A=0 := by
    rw [←Measure.fst_apply (measurableSet_singleton x).compl,P.first,Measure.dirac_apply]
    simp
  have hB : P.law B=0 := by
    rw [←Measure.snd_apply (measurableSet_singleton y).compl,P.second,Measure.dirac_apply]
    simp
  have e : ({(x,y)} : Set (X×Y))ᶜ=A∪B := by
    ext u
    rcases u with ⟨u,v⟩
    change (u,v) ≠ (x,y) ↔ u ≠ x ∨ v ≠ y
    constructor
    · intro h
      by_cases hx : u=x
      · exact Or.inr (fun hy=>h (Prod.ext hx hy))
      · exact Or.inl hx
    · rintro (h|h) e
      · exact h (congrArg Prod.fst e)
      · exact h (congrArg Prod.snd e)
  have hN : P.law ({(x,y)} : Set (X×Y))ᶜ=0 := by
    rw [e]
    exact measure_union_null hA hB
  have hOne : P.law.real ({(x,y)} : Set (X×Y))=1 := by
    have h := measureReal_add_measureReal_compl (μ:=P.law) (measurableSet_singleton (x,y))
    rw [probReal_univ] at h
    have hz : P.law.real ({(x,y)} : Set (X×Y))ᶜ=0 := by
      rw [measureReal_def,hN,ENNReal.toReal_zero]
    linarith
  exact ((measureReal_mono (μ:=P.law) (subset_univ Rᶜ)).trans_eq probReal_univ).antisymm
    (hOne ▸ measureReal_mono (singleton_subset_iff.mpr hxy))

theorem observable_formula_forces_reflection {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {R : Set (X×Y)} {Q : Z→Z→Prop} {p : X→Z} {q : Y→Z}
    (hp : Measurable p) (hq : Measurable q) (hf : ObservableFormula R Q p q) :
    ∀ x y,Q (p x) (q y)→(x,y)∈R := by
  intro x y hxy
  by_contra hn
  let μ : Measure X := Measure.dirac x
  let ν : Measure Y := Measure.dirac y
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac x))
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.dirac y))
  obtain ⟨U,mU,hU,he,_⟩ := hf μ ν
  let _ := observableCoupling_exists μ ν
  have hL : 1≤ObservableInfimum μ ν R := by
    apply le_csInf (range_nonempty _)
    rintro _ ⟨P,rfl⟩
    exact (observableCoupling_dirac_loss_one x y hn P).ge
  have hl : ObservableGap μ ν p q U≤0 := by
    unfold ObservableGap
    rw [show μ=Measure.dirac x from rfl,show ν=Measure.dirac y from rfl,Measure.map_dirac' hp,Measure.map_dirac' hq]
    simp only [measureReal_def,Measure.dirac_apply' _ mU]
    by_cases h : p x∈U
    · have hy : q y∈U := hU h hxy
      simp [indicator_of_mem h,indicator_of_mem hy]
    · simp [indicator_of_notMem h,ENNReal.toReal_nonneg]
  linarith

/-- Full observable-cuts theorem, with analytic data in their intrinsic
standard Borel form and the actual measure of the analytic event. -/
theorem printed_observable_cuts_10_5_2 {X Y Z : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    (R : Set (X×Y)) (hR : AnalyticPresentedSet R) (Q : Z→Z→Prop)
    (hQr : ∀ z,Q z z) (hQt : ∀ {x y z},Q x y→Q y z→Q x z)
    (hQ : AnalyticPresentedSet {z : Z×Z | Q z.1 z.2})
    (p : X→Z) (q : Y→Z) (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ x y,(x,y)∈R→Q (p x) (q y)) :
    ((∀ x y,Q (p x) (q y)→(x,y)∈R) ↔ ObservableFormula R Q p q) ∧
    (physicalRepairDepth R≠⊤ →
      ∀ (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        ∃ P : ObservableCoupling μ ν,P.law.real Rᶜ=ObservableInfimum μ ν R) := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  let := upgradeStandardBorel Z
  have RAn : AnalyticSet R := analyticPresentedSet_exact.mp hR
  have QAn : AnalyticSet {z : Z×Z | Q z.1 z.2} := analyticPresentedSet_exact.mp hQ
  exact ⟨⟨reflected_observable_formula R RAn Q hQr hQt QAn p q hp hq hP,
    observable_formula_forces_reflection hp hq⟩,
    fun h μ ν _ _=>observable_infimum_attained_of_finite_depth μ ν R RAn h⟩

end InvariantsUniversality.InvariantChoice.ObservableOrder
end
#print axioms InvariantsUniversality.InvariantChoice.ObservableOrder.printed_observable_cuts_10_5_2
