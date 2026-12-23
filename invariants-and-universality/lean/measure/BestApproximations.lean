module
public import FiniteRankClassification
import all FiniteRankClassification
import all MeasureGeometry
import all Solution
public section

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators SignedVariation Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 630000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

abbrev TraceLiftIndex (P : Y→Measure S) (p : S→X) := {i : Y // EventTrace p (P i)}

def traceLift (P : Y→Measure S) (p : S→X) (i : TraceLiftIndex P p) : Measure S := P i.1

instance traceLift_finite (i : TraceLiftIndex P p) : IsFiniteMeasure (traceLift P p i) :=
  inferInstanceAs (IsFiniteMeasure (P i.1))

include hp hP hFull in
theorem actualLift_affineExtreme_iff_trace (i : Y) :
    AffineExtremeLift (range P) (P i) ↔ EventTrace p (P i) := by
  apply affineExtremeLift_iff_eventTrace _ hp
  · rintro _ ⟨j,rfl⟩
    exact (hP j).trans (hP i).symm
  · intro a ha hm
    have hma : a.map p=μ := hm.trans (hP i)
    letI : IsFiniteMeasure a := measure_solidHull_finite hp hma.le
    exact hFull a ((CountablyGeneratedAC.generator P i).trans_ac ha) hma

include hp in
theorem measure_le_of_trace_marginal_le {e a b : Measure S}
    (h : EventTrace p e) (ha : a≪e) (hb : b≪e) (hle : a.map p≤b.map p) :
    a≤b := by
  apply Measure.le_iff.mpr
  intro A hA
  obtain ⟨B,hB,hEq⟩ := h A hA
  rw [measure_congr (ha.ae_eq hEq),measure_congr (hb.ae_eq hEq),
      ← Measure.map_apply hp hB,← Measure.map_apply hp hB]
  exact hle B

include hp in
theorem deterministic_principalPart_eq_inf
    (ρ e : Measure S) [IsFiniteMeasure ρ] [IsFiniteMeasure e]
    (h : EventTrace p e) (hMap : ρ.map p≤e.map p) :
    finiteBandPart (fun _ : Unit => e) ρ=ρ⊓e := by
  let G (_ : Unit) := e
  let a := finiteBandPart G ρ
  have hρ : a≤ρ := finiteBandPart_le G ρ
  have ha : a≪e := by
    obtain ⟨J,hJ,hAC⟩ := finiteBandPart_mem G ρ
    exact hAC.trans (measureSum_absolutelyContinuous_exact (fun _ => Measure.AbsolutelyContinuous.rfl))
  have he : a≤e :=
    measure_le_of_trace_marginal_le hp h ha Measure.AbsolutelyContinuous.rfl
      ((Measure.map_mono hρ hp).trans hMap)
  exact le_antisymm (le_inf hρ he) (finiteBandPart_greatest G
    ((CountablyGeneratedAC.generator G ()).mono inf_le_right) inf_le_left)

def tracePrincipalProjection (i : TraceLiftIndex P p) :
    PositiveBandArrow P P := sourceBandProjectionArrow P (fun _ : Unit => P i.1)

theorem tracePrincipalProjection_variation (i : TraceLiftIndex P p) (s : signedGeneratedBand P) :
    ‖(tracePrincipalProjection i).toSignedLinear s‖≤1*‖s‖ := by
  rw [one_mul]
  change (‖((tracePrincipalProjection i).toSignedLinear s).1‖ : ℝ)≤‖s.1‖
  rw [SignedVariation.norm_eq_value,SignedVariation.norm_eq_value]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact (tracePrincipalProjection i).signedVal_totalVariation_le
    (fun a _ h => finiteBandPart_le _ a univ) s

def traceExposingFunctional (i : TraceLiftIndex P p) : signedGeneratedBand P →L[ℝ] ℝ :=
  (signedEventContinuousLinear MeasurableSet.univ).comp
    ((tracePrincipalProjection i).toSignedLinear.mkContinuous 1 (tracePrincipalProjection_variation i))

theorem traceExposingFunctional_value (i : TraceLiftIndex P p) (j : Y) :
    traceExposingFunctional i (signedPhysicalRow P j)=
      (finiteBandPart (fun _ : Unit => P i.1) (P j)).real univ := by
  let D := tracePrincipalProjection i
  letI := D.finite (P j) (CountablyGeneratedAC.generator P j)
  have h := D.signedVal_positive (P j) (CountablyGeneratedAC.generator P j)
  change D.signedVal (signedPhysicalRow P j)=(D.map (P j)).toSignedMeasure at h
  change (D.signedVal (signedPhysicalRow P j)) univ=_
  rw [h,Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
  rfl

include hp hP in
theorem deterministic_extreme_exposes_halfTV
    (i : TraceLiftIndex P p) (j : Y) :
    overlapDistance (P j) (P i.1)=
      (μ univ).toReal-traceExposingFunctional i (signedPhysicalRow P j) := by
  rw [traceExposingFunctional_value,deterministic_principalPart_eq_inf hp (P j) (P i.1) i.2
    ((hP j).trans (hP i.1).symm).le,overlapDistance]
  have hM : P j univ=μ univ := by
    simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ] using
      congrArg (fun a : Measure X => a univ) (hP j)
  rw [hM]
  rfl

include hp hP in
theorem deterministic_extreme_norm_distance
    (i : TraceLiftIndex P p) (j : Y) :
    dist (signedPhysicalRow P j) (signedPhysicalRow P i.1) =
      2*((μ univ).toReal-traceExposingFunctional i (signedPhysicalRow P j)) := by
  rw [← deterministic_extreme_exposes_halfTV hp hP i,dist_eq_norm]
  have hm : (P j) univ=(P i.1) univ := by
    simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ] using
      congrArg (fun a : Measure X => a univ) ((hP j).trans (hP i.1).symm)
  rw [overlapDistance_eq_half_totalVariation _ _ hm]
  change ‖(P j).toSignedMeasure-(P i.1).toSignedMeasure‖ =
    2 * ((((P j).toSignedMeasure-(P i.1).toSignedMeasure).totalVariation univ).toReal/2)
  rw [SignedVariation.norm_eq_value,SignedVariation.value]
  ring

#print axioms deterministic_principalPart_eq_inf
#print axioms deterministic_extreme_norm_distance
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators SignedVariation Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 630000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

theorem traceBandPart_overlap_lower (i j : Y)
    (hj : CountablyGeneratedAC (traceLift P p) (P j)) :
    (P i⊓P j) univ ≤ (finiteBandPart (traceLift P p) (P i)) univ :=
  finiteBandPart_greatest (traceLift P p) (hj.mono inf_le_right) inf_le_left univ

theorem traceBandPart_real_deficit (i : Y) :
    (P i univ).toReal-((finiteBandPart (traceLift P p) (P i)) univ).toReal =
      ((finiteBandRest (traceLift P p) (P i)) univ).toReal := by
  let G := traceLift P p
  have e := congrArg (fun a : Measure S => a univ) (finiteBandPart_add_rest G (P i))
  rw [Measure.add_apply] at e
  letI : IsFiniteMeasure (finiteBandPart G (P i)) := isFiniteMeasure_of_le _ (finiteBandPart_le _ _)
  letI : IsFiniteMeasure (finiteBandRest G (P i)) := isFiniteMeasure_of_le _ (finiteBandRest_le _ _)
  have ee := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at ee
  linarith

theorem traceBandPart_residual_distance_lower (i j : Y)
    (hj : CountablyGeneratedAC (traceLift P p) (P j)) :
    ((finiteBandRest (traceLift P p) (P i)) univ).toReal ≤ overlapDistance (P i) (P j) := by
  rw [← traceBandPart_real_deficit (p := p) i,overlapDistance]
  apply sub_le_sub_left
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top (P i) univ)
    (finiteBandPart_le (traceLift P p) (P i) univ)) (traceBandPart_overlap_lower i j hj)

include hp hP hFull in
/-- The first exact attained projection formula: keep the entire
deterministic-band component, and fill its missing base marginal by the
given single extreme. No countability assumptions on the ambient spaces. -/
theorem nearest_traceBandLift (i : Y) (e : TraceLiftIndex P p) :
    ∃ j, CountablyGeneratedAC (traceLift P p) (P j) ∧
      overlapDistance (P i) (P j) =
        ((finiteBandRest (traceLift P p) (P i)) univ).toReal ∧
      ∀ k, CountablyGeneratedAC (traceLift P p) (P k) →
        overlapDistance (P i) (P j) ≤ overlapDistance (P i) (P k) := by
  let G := traceLift P p
  let a := finiteBandPart G (P i)
  let r := finiteBandRest G (P i)
  have hAM : a.map p + r.map p=μ := by
    rw [← Measure.map_add _ _ hp,finiteBandPart_add_rest,hP]
  letI : IsFiniteMeasure r := isFiniteMeasure_of_le _ (finiteBandRest_le G (P i))
  let b := baseDensityRow p μ (P e.1) (r.map p)
  have hbM : b.map p=r.map p := baseDensityRow_map hp (hP e.1)
    (by rw [← hAM]; exact (Measure.le_add_left le_rfl).absolutelyContinuous)
  have hb : CountablyGeneratedAC G b := (CountablyGeneratedAC.generator G e).trans_ac
    (baseDensityRow_AC _ _ _ _)
  have ha : CountablyGeneratedAC G a := finiteBandPart_mem G (P i)
  let v := a+b
  have hm : v.map p=μ := by
    change (a+b).map p=μ
    rw [Measure.map_add _ _ hp,hbM,hAM]
  letI : IsFiniteMeasure v := measure_solidHull_finite hp hm.le
  have hv : CountablyGeneratedAC G v := ha.add hb
  have hV := hv.of_generators (fun e => CountablyGeneratedAC.generator P e.1)
  obtain ⟨j,hj⟩ := hFull v hV hm
  have hjG : CountablyGeneratedAC G (P j) := hj ▸ hv
  have hMeet : P i⊓P j=a := le_antisymm
    (finiteBandPart_greatest G (hjG.mono inf_le_right) inf_le_left)
    (le_inf (finiteBandPart_le G _) (hj.symm ▸ Measure.le_add_right le_rfl))
  have eq : overlapDistance (P i) (P j)=r.real univ := by
    rw [overlapDistance,hMeet,traceBandPart_real_deficit (p := p) i]
    rfl
  exact ⟨j,hjG,eq,fun k hk => eq ▸ traceBandPart_residual_distance_lower i k hk⟩

#print axioms nearest_traceBandLift
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators SignedVariation Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 580000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

theorem countable_subset_sequence_cover {I : Type*} {J : Set I} (hJ : J.Countable) (d : I) :
    ∃ f : ℕ→I, J⊆range f := by
  classical
  letI : Countable J := hJ.to_subtype
  obtain ⟨g,hg⟩ := exists_injective_nat J
  let f (n : ℕ) : I := if h : ∃ j : J, g j=n then (Classical.choose h).1 else d
  refine ⟨f,?_⟩
  intro i hi
  let j : J := ⟨i,hi⟩
  refine ⟨g j,?_⟩
  have ex : ∃ k : J, g k=g j := ⟨j,rfl⟩
  have eq := hg (Classical.choose_spec ex)
  rw [show f (g j)=(Classical.choose ex).1 from dite_eq_left ex,eq]

theorem traceFragment_absolutelyContinuous {ν e : Measure S} [IsFiniteMeasure ν] [IsFiniteMeasure e] :
    finiteBandPart (fun _ : Unit => e) ν≪e := by
  obtain ⟨J,hJ,hAC⟩ := finiteBandPart_mem (fun _ : Unit => e) ν
  exact hAC.trans (Measure.absolutelyContinuous_sum_left (fun _ => Measure.AbsolutelyContinuous.rfl))

structure TraceFragmentDecomposition (P : Y→Measure S) (p : S→X) (ρ : Measure S)
    [∀ j, IsFiniteMeasure (P j)] [IsFiniteMeasure ρ] where
  source : ℕ→TraceLiftIndex P p
  carrier : ℕ→Set S
  measurable_carrier : ∀ j, MeasurableSet (carrier j)
  disjoint : Pairwise (onFun Disjoint carrier)
  source_ac : ∀ j, ρ.restrict (carrier j)≪P (source j).1
  exact_projection : Measure.sum (fun j => ρ.restrict (carrier j)) =
    finiteBandPart (traceLift P p) ρ

/-- A countable physical chart for the deterministic part of a single
law on an arbitrary measurable host. A carrier is relative to this law;
there is no global countable roster of available extreme lifts. -/
theorem traceFragmentDecomposition_exists (ρ : Measure S) [IsFiniteMeasure ρ] (e₀ : TraceLiftIndex P p) :
    Nonempty (TraceFragmentDecomposition P p ρ) := by
  let G := traceLift P p
  let a := finiteBandPart G ρ
  obtain ⟨J,hJ,hAC⟩ := finiteBandPart_mem G ρ
  letI : Countable J := hJ.to_subtype
  obtain ⟨f,hf⟩ := countable_subset_sequence_cover hJ e₀
  let F (j : ℕ) := G (f j)
  let E (j : ℕ) := bandCarrier (fun _ : Unit => F j) ρ
  let C := disjointed E
  have hE (j : ℕ) : MeasurableSet (E j) := bandCarrier_measurable _ _
  have hC (j : ℕ) : MeasurableSet (C j) := MeasurableSet.disjointed hE j
  have hSub (j : ℕ) : C j⊆E j := disjointed_le _ _
  have hPieces (j : ℕ) : ρ.restrict (C j)≪F j :=
    (Measure.restrict_mono_set _ (hSub j)).absolutelyContinuous.trans
      (traceFragment_absolutelyContinuous (ν := ρ) (e := F j))
  have hFam (j : ℕ) : CountablyGeneratedAC F (ρ.restrict (C j)) :=
    (CountablyGeneratedAC.generator F j).trans_ac (hPieces j)
  have hCtl : CountablyGeneratedAC F a := by
    apply (CountablyGeneratedAC.sum (fun i : J => ?_)).trans_ac hAC
    obtain ⟨j,hj⟩ := hf i.2
    rw [← hj]
    exact CountablyGeneratedAC.generator F j
  have hSumU : ρ.restrict (⋃ j, E j)=Measure.sum (fun j => ρ.restrict (C j)) := by
    rw [← iUnion_disjointed (f := E),Measure.restrict_iUnion (disjoint_disjointed E) hC]
  have hUn := MeasurableSet.iUnion hE
  have hs (j : ℕ) : ρ.restrict (⋃ k, E k)ᶜ ⟂ₘ F j :=
    (finiteBandRest_singular (fun _ : Unit => F j) ρ ()).mono
      (Measure.restrict_mono_set _ (compl_subset_compl.mpr (subset_iUnion E j))) le_rfl
  have eqF : finiteBandPart F ρ = Measure.sum (fun j => ρ.restrict (C j)) := by
    apply finiteBandPart_eq_of_split F _ (CountablyGeneratedAC.sum hFam) hs
    rw [← hSumU,Measure.restrict_add_restrict_compl hUn]
  have hl : finiteBandPart F ρ≤a :=
    finiteBandPart_greatest G ((finiteBandPart_mem F ρ).of_generators (fun j =>
      CountablyGeneratedAC.generator G (f j))) (finiteBandPart_le F ρ)
  have hr : a≤finiteBandPart F ρ := finiteBandPart_greatest F hCtl (finiteBandPart_le G ρ)
  refine ⟨⟨f,C,hC,disjoint_disjointed _,hPieces,?_⟩⟩
  exact eqF.symm.trans (le_antisymm hl hr)

#print axioms traceFragmentDecomposition_exists
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp in
theorem fragment_density_over_base {e r : Measure S} [IsFiniteMeasure e] [IsFiniteMeasure r]
    (hE : EventTrace p e) (hMap : e.map p=μ) (hAC : r≪e) :
    e.withDensity (((r.map p).rnDeriv μ)∘p)=r := by
  have h := (hAC.map hp).trans hMap.absolutelyContinuous
  apply eq_of_eventTrace_of_ac_of_map_eq hp hE (withDensity_absolutelyContinuous _ _) hAC
  rw [map_withDensity_pullback_exact hp _ (Measure.measurable_rnDeriv _ _),hMap]
  exact Measure.withDensity_rnDeriv_eq _ _ h

include hp hP hFull in
theorem countableTracePasting_exact
    (e : ℕ→TraceLiftIndex P p) (g : X→ℕ) (hg : Measurable g) :
    ∃ j : TraceLiftIndex P p, P j.1 =
      Measure.sum (fun k => (P (e k).1).restrict (p ⁻¹' (g ⁻¹' {k}))) := by
  classical
  let A (k : ℕ) := g ⁻¹' {k}
  let a (k : ℕ) := (P (e k).1).restrict (p ⁻¹' A k)
  let ρ := Measure.sum a
  have hA (k : ℕ) : MeasurableSet (A k) := hg (measurableSet_singleton _)
  have hd : Pairwise (onFun Disjoint A) := by
    intro i j h
    apply disjoint_left.mpr
    intro x hi hj
    exact h (hi.symm.trans hj)
  have hCov : (⋃ k, A k)=univ := by
    apply eq_univ_of_forall
    exact fun x => mem_iUnion.mpr ⟨g x,rfl⟩
  have hMap (k : ℕ) : (a k).map p=μ.restrict (A k) := by
    rw [show a k = _ from rfl,← Measure.restrict_map hp (hA k),hP]
  have hm : ρ.map p=μ := by
    rw [Measure.map_sum hp.aemeasurable,show (fun k => (a k).map p)=fun k => μ.restrict (A k) from funext hMap,
      ← Measure.restrict_iUnion hd hA,hCov,Measure.restrict_univ]
  letI : IsFiniteMeasure ρ := measure_solidHull_finite hp hm.le
  have hGen : CountablyGeneratedAC P ρ :=
    CountablyGeneratedAC.sum (fun k => (CountablyGeneratedAC.generator P (e k).1).mono Measure.restrict_le_self)
  obtain ⟨i,hi⟩ := hFull ρ hGen hm
  have hTr : EventTrace p ρ := by
    intro C hC
    have hh (k : ℕ) := (e k).2 C hC
    choose D hD hEq using hh
    let E := ⋃ k, A k∩D k
    refine ⟨E,MeasurableSet.iUnion (fun k => (hA k).inter (hD k)),?_⟩
    have hs (k : ℕ) : C =ᵐ[a k] p ⁻¹' E := by
      have h₁ := (hEq k).filter_mono
        (Measure.restrict_le_self.absolutelyContinuous : a k≪P (e k).1).ae_le
      have h₂ := ae_restrict_mem (μ := P (e k).1) (hp (hA k))
      filter_upwards [h₁,h₂] with s h1 h2
      change (s∈C)=(p s∈E)
      apply propext
      have h1' : s∈C ↔ p s∈D k := Iff.of_eq h1
      constructor
      · exact fun h => mem_iUnion.mpr ⟨k,h2,h1'.mp h⟩
      · intro h
        obtain ⟨j,haj,hdj⟩ := mem_iUnion.mp h
        have eh : j=k := (show g (p s)=j from haj).symm.trans (show g (p s)=k from h2)
        exact h1'.mpr (eh ▸ hdj)
    have hE : MeasurableSet E := MeasurableSet.iUnion (fun k => (hA k).inter (hD k))
    apply ae_eq_set.mpr
    constructor
    · rw [Measure.sum_apply _ (hC.diff (hp hE))]
      exact ENNReal.tsum_eq_zero.mpr (fun k => (ae_eq_set.mp (hs k)).1)
    · rw [Measure.sum_apply _ ((hp hE).diff hC)]
      exact ENNReal.tsum_eq_zero.mpr (fun k => (ae_eq_set.mp (hs k)).2)
  exact ⟨⟨i,hi.symm ▸ hTr⟩,hi⟩

#print axioms fragment_density_over_base
#print axioms countableTracePasting_exact
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000
variable {X : Type*} [MeasurableSpace X]

theorem summable_weights_attain_max (f : ℕ→ℝ≥0∞) (hf : (∑' j, f j)≠⊤) :
    ∃ i, ∀ j, f j≤f i := by
  by_cases h : ∃ i, f i≠0
  · obtain ⟨a,ha⟩ := h
    let I := {i | f a≤f i}
    have hI : I.Finite := ENNReal.finite_const_le_of_tsum_ne_top hf ha
    obtain ⟨i,hi,hmax⟩ := Set.exists_max_image I f hI ⟨a,show a∈I from (show f a≤f a from le_rfl)⟩
    exact ⟨i,fun j => by
      by_cases hJ : j∈I
      · exact hmax j hJ
      · exact (le_of_not_ge hJ).trans hi⟩
  · exact ⟨0,fun j => by
      have hj : f j=0 := not_ne_iff.mp (fun e => h ⟨j,e⟩)
      rw [hj]
      exact zero_le⟩

theorem summable_weights_joint_measurable_max
    (f : ℕ→X→ℝ≥0∞) (hf : ∀ j, Measurable (f j))
    (hfinite : ∀ x, (∑' j, f j x)≠⊤) :
    ∃ g : X→ℕ, Measurable g ∧ ∀ x j, f j x≤f (g x) x := by
  classical
  let Q (x : X) (i : ℕ) := ∀ j, f j x≤f i x
  have he (x : X) : ∃ i, Q x i := summable_weights_attain_max (fun j => f j x) (hfinite x)
  let g (x : X) := Nat.find (he x)
  have hQ (i : ℕ) : MeasurableSet {x | Q x i} := by
    have e : {x | Q x i}=⋂ j, {x | f j x≤f i x} := by ext x; simp [Q]
    rw [e]
    exact MeasurableSet.iInter (fun j => measurableSet_le (hf j) (hf i))
  refine ⟨g,measurable_to_countable ?_,fun x => Nat.find_spec (he x)⟩
  intro y
  let i := g y
  have e : g ⁻¹' {g y} = {x | Q x i} ∩ ⋂ j : {j : ℕ // j < i}, {x | ¬ Q x j.1} := by
    ext x
    change Nat.find (he x)=i ↔ _
    rw [Nat.find_eq_iff]
    simp
  rw [e]
  exact (hQ i).inter (MeasurableSet.iInter (fun j => (hQ j.1).compl))

structure LargestFiniteWeightHead (f : ℕ→X→ℝ≥0∞) (n : ℕ) where
  select : Fin n→X→ℕ
  mass : Fin n→X→ℝ≥0∞
  select_measurable : ∀ i, Measurable (select i)
  mass_measurable : ∀ i, Measurable (mass i)
  exact_cells : ∀ x j, (∑ i, if select i x=j then mass i x else 0)=0 ∨
    (∑ i, if select i x=j then mass i x else 0)=f j x
  optimal : ∀ x (s : Finset ℕ), s.card≤n → (∑ j ∈ s, f j x)≤∑ i, mass i x

/-- Measurable greedy sort of the finite head of a summable countable
family. Zero padding may repeat an index but can never repeat its mass. -/
theorem largestFiniteWeightHead_exists
    (f : ℕ→X→ℝ≥0∞) (hf : ∀ j, Measurable (f j))
    (hfinite : ∀ x, (∑' j, f j x)≠⊤) (n : ℕ) :
    Nonempty (LargestFiniteWeightHead f n) := by
  classical
  induction n generalizing f with
  | zero =>
      refine ⟨⟨Fin.elim0,Fin.elim0,(fun i => i.elim0),(fun i => i.elim0),fun x j => Or.inl ?_,?_⟩⟩
      · simp
      · intro x s hs
        have he : s=∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
        simp [he]
  | succ n ih =>
      obtain ⟨g,hg,hMax⟩ := summable_weights_joint_measurable_max f hf hfinite
      let b (x : X) := f (g x) x
      have hb : Measurable b := by
        intro D hD
        have he : b ⁻¹' D = ⋃ j, (g ⁻¹' {j})∩(f j ⁻¹' D) := by
          ext x
          constructor
          · intro h
            exact mem_iUnion.mpr ⟨g x,rfl,h⟩
          · intro h
            obtain ⟨j,hj,hx⟩ := mem_iUnion.mp h
            have e : g x=j := hj
            change f (g x) x ∈ D
            rwa [e]
        rw [he]
        exact MeasurableSet.iUnion (fun j => (hg (measurableSet_singleton j)).inter (hf j hD))
      let f' (j : ℕ) (x : X) := if g x=j then 0 else f j x
      have hf' (j : ℕ) : Measurable (f' j) :=
        measurable_const.ite (hg (measurableSet_singleton j)) (hf j)
      have hfinite' (x : X) : (∑' j, f' j x)≠⊤ := ne_top_of_le_ne_top (hfinite x)
        (ENNReal.tsum_le_tsum (fun j => by by_cases h : g x=j <;> simp [f',h]))
      obtain ⟨F⟩ := ih f' hf' hfinite'
      let u : Fin (n+1)→X→ℕ := Fin.cons g F.select
      let v : Fin (n+1)→X→ℝ≥0∞ := Fin.cons b F.mass
      have hu : ∀ i, Measurable (u i) := Fin.cases (by simpa [u] using hg)
        (fun i => by simpa [u] using F.select_measurable i)
      have hv : ∀ i, Measurable (v i) := Fin.cases (by simpa [v] using hb)
        (fun i => by simpa [v] using F.mass_measurable i)
      refine ⟨⟨u,v,hu,hv,?_,?_⟩⟩
      · intro x j
        have h := F.exact_cells x j
        by_cases e : g x=j
        · have ez : f' j x=0 := by simp [f',e]
          rw [ez,or_self] at h
          apply Or.inr
          simp [Fin.sum_univ_succ,u,v,e,h,b]
        · rcases h with h | h
          · exact Or.inl (by simp [Fin.sum_univ_succ,u,v,e,h])
          · exact Or.inr (by simp [Fin.sum_univ_succ,u,v,e,h,f'])
      · intro x s hs
        simp only [Fin.sum_univ_succ,v,Fin.cons_zero,Fin.cons_succ]
        by_cases e : s.Nonempty
        · have ex : ∃ j∈s, g x∈s → j=g x := by
            by_cases j : g x∈s
            · exact ⟨_,j,fun _ => rfl⟩
            · obtain ⟨k,hk⟩ := e
              exact ⟨k,hk,fun h => False.elim (j h)⟩
          obtain ⟨j,hj,hjg⟩ := ex
          have hCard : (s.erase j).card≤n := by rw [Finset.card_erase_of_mem hj]; omega
          have hE (k : ℕ) (hk : k∈s.erase j) : f k x=f' k x := by
            have hk₀ : g x≠k := fun e => (Finset.mem_erase.mp hk).1
              (e.symm.trans (hjg (e.symm ▸ (Finset.mem_erase.mp hk).2)).symm)
            simp [f',hk₀]
          have hV := F.optimal x (s.erase j) hCard
          have eSum : (∑ k ∈ s.erase j, f k x)=(∑ k ∈ s.erase j, f' k x) :=
            Finset.sum_congr rfl hE
          rw [← eSum] at hV
          calc
            (∑ k ∈ s, f k x) = f j x + ∑ k ∈ s.erase j, f k x :=
              (Finset.add_sum_erase _ _ hj).symm
            _ ≤ b x + ∑ i, F.mass i x := add_le_add (hMax x j) hV
        · simp [Finset.not_nonempty_iff_eq_empty.mp e]

#print axioms largestFiniteWeightHead_exists
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 420000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)

structure TraceFragmentDensityChart (P : Y→Measure S) (p : S→X) (ρ : Measure S)
    [∀ j, IsFiniteMeasure (P j)] [IsFiniteMeasure ρ] where
  fragments : TraceFragmentDecomposition P p ρ
  mass : ℕ→X→ℝ≥0∞
  measurable_mass : ∀ j, Measurable (mass j)
  sum_le_one : ∀ x, (∑' j, mass j x)≤1
  actual_mass : ∀ j, (P (fragments.source j).1).withDensity (mass j∘p) =
    ρ.restrict (fragments.carrier j)

include hp hP in
theorem traceFragmentDensityChart_exists (i : Y) (e₀ : TraceLiftIndex P p) :
    Nonempty (TraceFragmentDensityChart P p (P i)) := by
  obtain ⟨F⟩ := traceFragmentDecomposition_exists (P i) e₀
  let a (j : ℕ) := (P i).restrict (F.carrier j)
  let γ (j : ℕ) := (a j).map p
  have hμ (j : ℕ) : γ j≤μ := (Measure.map_mono Measure.restrict_le_self hp).trans_eq (hP i)
  let f (j : ℕ) := (γ j).rnDeriv μ
  have hf (j : ℕ) : Measurable (f j) := Measure.measurable_rnDeriv _ _
  have hwith (j : ℕ) : μ.withDensity (f j)=γ j :=
    Measure.withDensity_rnDeriv_eq _ _ (hμ j).absolutelyContinuous
  let r (x : X) := ∑' j, f j x
  have hR : Measurable r := Measurable.tsum hf
  have hr : (∑' j, f j)=r := by
    funext x
    exact Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)
  let d := (finiteBandPart (traceLift P p) (P i)).map p
  letI : IsFiniteMeasure d := MeasureTheory.isFiniteMeasure_of_le μ
    ((Measure.map_mono (finiteBandPart_le _ _) hp).trans_eq (hP i))
  have hd : μ.withDensity r=d := by
    rw [← hr,withDensity_tsum hf]
    simp only [hwith]
    change (Measure.sum fun j => (a j).map p)=d
    rw [← Measure.map_sum hp.aemeasurable,F.exact_projection]
  have hdom : d≤μ := (Measure.map_mono (finiteBandPart_le _ _) hp).trans_eq (hP i)
  have hRN : d.rnDeriv μ=ᵐ[μ] r := by
    rw [← hd]
    exact Measure.rnDeriv_withDensity μ hR
  have hGood : ∀ᵐ x ∂μ, r x≤1 := by
    filter_upwards [hRN,Measure.rnDeriv_le_one_of_le hdom] with x hx h
    rwa [hx] at h
  let E := {x | r x≤1}
  have hE : MeasurableSet E := measurableSet_le hR measurable_const
  let g (j : ℕ) := E.indicator (f j)
  have hg (j : ℕ) : Measurable (g j) := (hf j).indicator hE
  have hSum (x : X) : (∑' j, g j x)≤1 := by
    by_cases h : x∈E
    · simpa [g,h] using (show r x≤1 from h)
    · simp [g,h]
  refine ⟨⟨F,g,hg,hSum,fun j => ?_⟩⟩
  have he := fragment_density_over_base hp (F.source j).2 (hP (F.source j).1) (F.source_ac j)
  have hh : (g j∘p)=ᵐ[P (F.source j).1] (f j∘p) := by
    have hgood : ∀ᵐ x ∂(P (F.source j).1).map p, x∈E := by rw [hP]; exact hGood
    filter_upwards [ae_of_ae_map hp.aemeasurable hgood] with x hx
    exact Set.indicator_of_mem hx _
  exact (withDensity_congr_ae hh).trans he

def FiniteTraceMixture (P : Y→Measure S) (p : S→X) (μ : Measure X) (n : ℕ) (v : Measure S) : Prop :=
  ∃ (e : Fin n→TraceLiftIndex P p) (w : Fin n→X→ℝ≥0∞),
    (∀ j, Measurable (w j)) ∧ (∀ᵐ x ∂μ, (∑ j, w j x)=1) ∧
    v=Measure.sum (fun j => (P (e j).1).withDensity (w j∘p))

theorem FiniteTraceMixture.in_trace_band {n : ℕ} {v : Measure S}
    (h : FiniteTraceMixture P p μ n v) : CountablyGeneratedAC (traceLift P p) v := by
  obtain ⟨e,w,_,_,rfl⟩ := h
  exact CountablyGeneratedAC.sum (fun j =>
    (CountablyGeneratedAC.generator (traceLift P p) (e j)).trans_ac (withDensity_absolutelyContinuous _ _))

include hp hP in
theorem FiniteTraceMixture.marginal {n : ℕ} {v : Measure S}
    (h : FiniteTraceMixture P p μ n v) : v.map p=μ := by
  obtain ⟨e,w,hw,hS,rfl⟩ := h
  rw [Measure.map_sum hp.aemeasurable]
  have he (j : Fin n) : ((P (e j).1).withDensity (w j∘p)).map p=μ.withDensity (w j) := by
    rw [map_withDensity_pullback_exact hp _ (hw j),hP]
  simp only [he]
  rw [← withDensity_tsum hw]
  have hh : (∑' j, w j)=ᵐ[μ] (1 : X→ℝ≥0∞) := by
    filter_upwards [hS] with x hx
    rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable),tsum_fintype]
    exact hx
  exact (withDensity_congr_ae hh).trans withDensity_one

#print axioms traceFragmentDensityChart_exists
#print axioms FiniteTraceMixture.marginal
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

theorem finiteSelectedWeight_totals {n : ℕ} (g : Fin n→ℕ) (w : Fin n→ℝ≥0∞) :
    (∑' j, ∑ i, if g i=j then w i else 0) = ∑ i, w i := by
  classical
  have e : (∑' j, ∑ i, if g i=j then w i else 0) =
      ∑' j, ∑' i : Fin n, if g i=j then w i else 0 := by
    apply tsum_congr
    intro j
    rw [tsum_fintype]
  rw [e,ENNReal.tsum_comm]
  have he (i : Fin n) : (∑' j : ℕ, if g i=j then w i else 0)=w i := by
    rw [tsum_eq_single (g i)]
    · simp
    · intro j hj
      simp [Ne.symm hj]
  simp only [he,tsum_fintype]

include hp in
theorem weighted_head_recombination
    {n : ℕ} (α : Fin n→X→ℕ) (hα : ∀ i, Measurable (α i))
    (c : Fin n→X→ℝ≥0∞) (hc : ∀ i, Measurable (c i))
    (e : ℕ→Measure S) (v : Fin n→Measure S)
    (hv : ∀ i, v i=Measure.sum (fun j => (e j).restrict (p ⁻¹' ((α i) ⁻¹' {j})))) :
    (Measure.sum fun i => (v i).withDensity (c i∘p)) =
      Measure.sum (fun j => (e j).withDensity ((fun x => ∑ i, if α i x=j then c i x else 0)∘p)) := by
  classical
  have e₁ (i : Fin n) (j : ℕ) : ((e j).restrict (p ⁻¹' ((α i) ⁻¹' {j}))).withDensity (c i∘p) =
      (e j).withDensity ((fun x => if α i x=j then c i x else 0)∘p) := by
    let B := p ⁻¹' ((α i) ⁻¹' {j})
    have hB : MeasurableSet B := hp ((hα i) (measurableSet_singleton _))
    have he : B.indicator (c i∘p) = (fun x => if α i x=j then c i x else 0)∘p := by
      funext s
      by_cases e : α i (p s)=j <;> simp [B,e]
    rw [← he,withDensity_indicator hB]
  rw [show (fun i => (v i).withDensity (c i∘p)) =
    fun i => Measure.sum (fun j => (e j).withDensity ((fun x => if α i x=j then c i x else 0)∘p)) from
      funext (fun i => by rw [hv i,withDensity_sum]; exact congrArg Measure.sum (funext (e₁ i)))]
  rw [Measure.sum_comm]
  apply congrArg Measure.sum
  funext j
  let u (i : Fin n) (s : S) := if α i (p s)=j then c i (p s) else 0
  have hu (i : Fin n) : Measurable (u i) :=
    ((hc i).comp hp).ite ((hα i).comp hp (measurableSet_singleton _)) measurable_const
  have eq : (∑' i, u i) = (fun x => ∑ i, if α i x=j then c i x else 0)∘p := by
    funext s
    rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable),tsum_fintype]
    rfl
  rw [← eq,withDensity_tsum hu]
  rfl

include hp hP hFull in
/-- Retaining the largest-head mass yields one actual finite mixture of
physical extreme lifts, with no labels hypothesized in advance. -/
theorem finite_traceMixture_attains_largestHead_overlap_at_least
    (i : Y) (F : TraceFragmentDensityChart P p (P i)) (n : ℕ)
    (H : LargestFiniteWeightHead F.mass (n+1)) :
    ∃ j, FiniteTraceMixture P p μ (n+1) (P j) ∧
      ∫⁻ x, (∑ k, H.mass k x) ∂μ ≤ (P i⊓P j) univ := by
  let α := H.select
  let w := H.mass
  let e := F.fragments.source
  let g (j : ℕ) (x : X) := ∑ k, if α k x=j then w k x else 0
  have hSum (x : X) : (∑ k, w k x)≤1 := by
    rw [← finiteSelectedWeight_totals (fun k => α k x) (fun k => w k x)]
    exact (ENNReal.tsum_le_tsum (fun j => (H.exact_cells x j).elim
      (fun h => h.trans_le zero_le) le_of_eq)).trans (F.sum_le_one x)
  choose d hd using (fun k => countableTracePasting_exact hp hP hFull e (α k) (H.select_measurable k))
  let g₀ (k : Fin (n+1)) := P (d k).1
  let v := Measure.sum (fun k => (g₀ k).withDensity (w k∘p))
  have hv : v≤P i := by
    rw [show v = _ from weighted_head_recombination hp α H.select_measurable w H.mass_measurable _ g₀ hd]
    calc
      (Measure.sum fun j => (P (e j).1).withDensity (g j∘p)) ≤
          Measure.sum (fun j => (P (e j).1).withDensity (F.mass j∘p)) := by
        apply Measure.le_iff.mpr
        intro A hA
        rw [Measure.sum_apply _ hA,Measure.sum_apply _ hA]
        exact ENNReal.tsum_le_tsum (fun j => withDensity_mono
          (Eventually.of_forall (fun s => (H.exact_cells (p s) j).elim
            (fun h => h.trans_le zero_le) le_of_eq)) A)
      _ = finiteBandPart (traceLift P p) (P i) := by
        rw [show (fun j => (P (e j).1).withDensity (F.mass j∘p)) =
          (fun j => (P i).restrict (F.fragments.carrier j)) from funext F.actual_mass,
          F.fragments.exact_projection]
      _ ≤ P i := finiteBandPart_le _ _
  let r (x : X) := 1-∑ k, w k x
  have hr : Measurable r := measurable_const.sub (Finset.measurable_sum _ (fun k _ => H.mass_measurable k))
  let w' (k : Fin (n+1)) (x : X) := w k x + if k=0 then r x else 0
  have hw' (k : Fin (n+1)) : Measurable (w' k) := by
    by_cases hk : k=0
    · simpa [w',hk,w,← Pi.add_def] using (H.mass_measurable k).add hr
    · simpa [w',hk] using H.mass_measurable k
  have hExactly (x : X) : (∑ k, w' k x)=1 := by
    simp [w',Finset.sum_add_distrib,r,add_tsub_cancel_of_le (hSum x)]
  let u := Measure.sum (fun k => (g₀ k).withDensity (w' k∘p))
  have hu : FiniteTraceMixture P p μ (n+1) u := ⟨d,w',hw',Eventually.of_forall hExactly,rfl⟩
  have hMU := hu.marginal hp hP
  letI : IsFiniteMeasure u := measure_solidHull_finite hp hMU.le
  have hGen := hu.in_trace_band.of_generators (fun j => CountablyGeneratedAC.generator P j.1)
  obtain ⟨j,hj⟩ := hFull u hGen hMU
  have hvu : v≤u := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [show v = _ from rfl,show u = _ from rfl,Measure.sum_apply _ hA,Measure.sum_apply _ hA]
    exact ENNReal.tsum_le_tsum (fun k => withDensity_mono
      (Eventually.of_forall (fun s => self_le_add_right _ _)) A)
  have hvm : v.map p = μ.withDensity (fun x => ∑ k, w k x) := by
    rw [show v = _ from rfl,Measure.map_sum hp.aemeasurable]
    have he (k : Fin (n+1)) :
        ((g₀ k).withDensity (w k∘p)).map p=μ.withDensity (w k) := by
      rw [map_withDensity_pullback_exact hp _ (H.mass_measurable k),show (g₀ k).map p=μ from hP (d k).1]
    simp only [he]
    rw [← withDensity_tsum H.mass_measurable]
    congr 1
    funext x
    rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable),tsum_fintype]
  have hValue : v univ=∫⁻ x, (∑ k, H.mass k x) ∂μ := by
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,hvm,
      withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  exact ⟨j,hj ▸ hu,hValue ▸ (le_inf hv (hj.symm ▸ hvu)) univ⟩

#print axioms weighted_head_recombination
#print axioms finite_traceMixture_attains_largestHead_overlap_at_least
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 700000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)

theorem finite_labels_tsum_le_head {n : ℕ} {f : ℕ→X→ℝ≥0∞}
    (H : LargestFiniteWeightHead f n) (x : X)
    (B : Fin n→ℕ→Prop)
    (hDisj : ∀ i j k, B i j → B i k → j=k)
    (g : ℕ→ℝ≥0∞) (hg : ∀ j, g j≤f j x)
    (hB : ∀ j, g j≠0 → ∃ i, B i j) : (∑' j, g j)≤∑ i, H.mass i x := by
  classical
  let v (i : Fin n) : ℕ := if h : ∃ j, B i j then Classical.choose h else 0
  let J := Finset.univ.image v
  have hJ (j : ℕ) (hj : g j≠0) : j∈J := by
    obtain ⟨i,hi⟩ := hB j hj
    have h : ∃ k, B i k := ⟨j,hi⟩
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    exact (dite_eq_left h).trans (hDisj i _ _ (Classical.choose_spec h) hi)
  rw [tsum_eq_sum (s := J) (fun j hj => by
    by_contra h; exact hj (hJ j h))]
  exact (Finset.sum_le_sum (fun j _ => hg j)).trans
    (H.optimal x J (Finset.card_image_le.trans (by simp)))

include hp hP in
theorem finite_traceMixture_overlap_at_most_largestHead
    (i j : Y) {n : ℕ}
    (F : TraceFragmentDensityChart P p (P i)) (H : LargestFiniteWeightHead F.mass n)
    (hV : FiniteTraceMixture P p μ n (P j)) :
    (P i⊓P j) univ ≤ ∫⁻ x, (∑ k, H.mass k x) ∂μ := by
  classical
  have hVG := hV.in_trace_band
  obtain ⟨e,w,hw,hwSum,he⟩ := hV
  let C := F.fragments.carrier
  let τ := P i⊓P j
  let σ (q : ℕ) := τ.restrict (C q)
  let a (q : ℕ) := (P i).restrict (C q)
  let b (q : ℕ) := (σ q).map p
  letI : IsFiniteMeasure τ := isFiniteMeasure_of_le _ (inf_le_left : τ≤P i)
  have hAC : CountablyGeneratedAC (traceLift P p) τ :=
    hVG.mono inf_le_right
  have hBand : τ≤finiteBandPart (traceLift P p) (P i) :=
    finiteBandPart_greatest _ hAC inf_le_left
  have hU : finiteBandPart (traceLift P p) (P i)=(P i).restrict (⋃ q,C q) := by
    rw [← F.fragments.exact_projection,Measure.restrict_iUnion F.fragments.disjoint F.fragments.measurable_carrier]
  have hτ := Measure.restrict_eq_self_of_ae_mem
    (hBand.absolutelyContinuous.ae_le (hU ▸ ae_restrict_mem (μ := P i)
      (MeasurableSet.iUnion F.fragments.measurable_carrier)))
  have hσ : Measure.sum σ=τ := by
    rw [← Measure.restrict_iUnion F.fragments.disjoint F.fragments.measurable_carrier,hτ]
  have hbμ (q : ℕ) : b q≤μ := by
    rw [← hP i]
    exact Measure.map_mono (Measure.restrict_le_self.trans inf_le_left) hp
  let g (q : ℕ) := (b q).rnDeriv μ
  have hgM (q : ℕ) : Measurable (g q) := Measure.measurable_rnDeriv _ _
  have hgB (q : ℕ) : μ.withDensity (g q)=b q :=
    Measure.withDensity_rnDeriv_eq _ _ (hbμ q).absolutelyContinuous
  have hgLe (q : ℕ) : g q≤ᵐ[μ] F.mass q := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hgM q)
    intro A hA _
    rw [← withDensity_apply _ hA, ← withDensity_apply _ hA, hgB]
    have hm : μ.withDensity (F.mass q)=(a q).map p := by
      rw [← hP (F.fragments.source q).1,← map_withDensity_pullback_exact hp _ (F.measurable_mass q),
        F.actual_mass]
    rw [hm]
    exact Measure.map_mono (Measure.restrict_mono_measure (inf_le_left : τ≤P i) (C q)) hp A
  have hEx (k : Fin n) (q : ℕ) := (e k).2 (C q) (F.fragments.measurable_carrier q)
  choose U hUm hUe using hEx
  have hUnique (k : Fin n) (q r : ℕ) (hqr : q≠r) :
      ∀ᵐ x ∂μ, ¬ (x∈U k q ∧ x∈U k r) := by
    rw [← hP (e k).1]
    apply (ae_map_iff hp.aemeasurable ((hUm k q).inter (hUm k r)).compl).mpr
    filter_upwards [hUe k q,hUe k r] with s hq hr
    intro hs
    exact (disjoint_left.mp (F.fragments.disjoint hqr))
      ((Iff.of_eq hq).mpr hs.1) ((Iff.of_eq hr).mpr hs.2)
  have hUnique' : ∀ᵐ x ∂μ, ∀ k q r, x∈U k q → x∈U k r → q=r := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro r
    by_cases eq : q=r
    · exact Eventually.of_forall (fun _ _ _ => eq)
    · exact (hUnique k q r eq).mono (fun _ hn hq hr => (hn ⟨hq,hr⟩).elim)
  have hSupport (q : ℕ) : ∀ᵐ x ∂μ, g q x≠0 → ∃ k, x∈U k q := by
    let D := ⋃ k, U k q
    have hD : MeasurableSet D := MeasurableSet.iUnion (fun k => hUm k q)
    have hz : (P j) (p ⁻¹' Dᶜ ∩ C q)=0 := by
      have hA := (hp hD.compl).inter (F.fragments.measurable_carrier q)
      rw [he,Measure.sum_apply _ hA]
      apply ENNReal.tsum_eq_zero.mpr
      intro k
      apply withDensity_absolutelyContinuous (P (e k).1) (w k∘p)
      have hn : ∀ᵐ s ∂P (e k).1, s ∉ p ⁻¹' Dᶜ ∩ C q := by
        filter_upwards [hUe k q] with s he
        intro hs
        exact hs.1 (mem_iUnion.mpr ⟨k,(Iff.of_eq he).mp hs.2⟩)
      simpa only [not_not,Set.ofPred_mem_eq] using (ae_iff.mp hn)
    have hz' : b q Dᶜ=0 := by
      rw [Measure.map_apply hp hD.compl,Measure.restrict_apply (hp hD.compl)]
      exact le_antisymm ((show τ≤P j from inf_le_right) _ |>.trans_eq hz) bot_le
    have ea : ∀ᵐ x ∂(μ.withDensity (g q)), x∈D := by
      rw [hgB,ae_iff]
      exact hz'
    exact ((ae_withDensity_iff (hgM q)).mp ea).mono
      (fun x h hg => mem_iUnion.mp (h hg))
  have hPoint : ∀ᵐ x ∂μ, (∑' q, g q x)≤∑ k, H.mass k x := by
    filter_upwards [ae_all_iff.mpr hgLe,ae_all_iff.mpr hSupport,hUnique'] with x hle hs hu
    exact finite_labels_tsum_le_head H x (fun k q => x∈U k q) hu (fun q => g q x) hle hs
  have hMass : τ univ = ∫⁻ x, (∑' q, g q x) ∂μ := by
    rw [lintegral_tsum (fun q => (hgM q).aemeasurable),← hσ,Measure.sum_apply _ MeasurableSet.univ]
    apply tsum_congr
    intro q
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,hgB,
      Measure.map_apply hp MeasurableSet.univ,preimage_univ]
  rw [hMass]
  exact lintegral_mono_ae hPoint

#print axioms finite_traceMixture_overlap_at_most_largestHead
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators SignedVariation Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP in
theorem traceExposingFunctional_at_extreme (e : TraceLiftIndex P p) :
    traceExposingFunctional e (signedPhysicalRow P e.1)=(μ univ).toReal := by
  have h := deterministic_extreme_norm_distance hp hP e e.1
  rw [dist_self] at h
  linarith

include hp hP in
theorem traceExposingFunctional_globally_maximal (e : TraceLiftIndex P p) (j : Y) :
    traceExposingFunctional e (signedPhysicalRow P j)≤
    traceExposingFunctional e (signedPhysicalRow P e.1) := by
  have h := deterministic_extreme_norm_distance hp hP e j
  rw [traceExposingFunctional_at_extreme hp hP]
  linarith [dist_nonneg (x := signedPhysicalRow P j) (y := signedPhysicalRow P e.1)]

include hp hP in
theorem traceExtreme_strongly_exposed (e : TraceLiftIndex P p) {I : Type*}
    (l : Filter I) (z : I→Y)
    (h : Tendsto (fun i => traceExposingFunctional e (signedPhysicalRow P (z i))) l
      (𝓝 (traceExposingFunctional e (signedPhysicalRow P e.1)))) :
    Tendsto (fun i => signedPhysicalRow P (z i)) l (𝓝 (signedPhysicalRow P e.1)) := by
  rw [traceExposingFunctional_at_extreme hp hP] at h
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [deterministic_extreme_norm_distance hp hP]
  have hc : Tendsto (fun _ : I => (μ univ).toReal) l (𝓝 (μ univ).toReal) := tendsto_const_nhds
  have h' := hc.sub h
  have h2 : Tendsto (fun _ : I => (2:ℝ)) l (𝓝 2) := tendsto_const_nhds
  have hh := h2.mul h'
  simpa only [sub_self,mul_zero] using hh

include hp hP in
theorem traceExtreme_weak_tendsto_iff_norm (e : TraceLiftIndex P p) {I : Type*}
    (l : Filter I) (z : I→Y) :
    Tendsto (fun i => toWeakSpace ℝ (signedGeneratedBand P) (signedPhysicalRow P (z i))) l
      (𝓝 (toWeakSpace ℝ (signedGeneratedBand P) (signedPhysicalRow P e.1))) ↔
    Tendsto (fun i => signedPhysicalRow P (z i)) l (𝓝 (signedPhysicalRow P e.1)) := by
  constructor
  · intro h
    have hx := (WeakBilin.eval_continuous (topDualPairing ℝ (signedGeneratedBand P)).flip
      (traceExposingFunctional e)).tendsto
        (toWeakSpace ℝ (signedGeneratedBand P) (signedPhysicalRow P e.1))
    exact traceExtreme_strongly_exposed hp hP e l z (hx.comp h)
  · intro h
    exact ((toWeakSpaceCLM ℝ (signedGeneratedBand P)).continuous.tendsto _).comp h

include hp hP hFull in
theorem nearest_finite_traceMixture (i : Y) (e₀ : TraceLiftIndex P p) (n : ℕ) :
    ∃ (F : TraceFragmentDensityChart P p (P i))
      (H : LargestFiniteWeightHead F.mass (n+1)) (j : Y),
      FiniteTraceMixture P p μ (n+1) (P j) ∧
      overlapDistance (P i) (P j) =
        (μ univ).toReal-(∫⁻ x, ∑ k,H.mass k x ∂μ).toReal ∧
      ∀ k, FiniteTraceMixture P p μ (n+1) (P k) →
        overlapDistance (P i) (P j)≤overlapDistance (P i) (P k) := by
  obtain ⟨F⟩ := traceFragmentDensityChart_exists hp hP i e₀
  obtain ⟨H⟩ := largestFiniteWeightHead_exists F.mass F.measurable_mass
    (fun x => ne_top_of_le_ne_top (by norm_num) (F.sum_le_one x)) (n+1)
  obtain ⟨j,hj,hLower⟩ := finite_traceMixture_attains_largestHead_overlap_at_least hp hP hFull i F n H
  have hMass : (P i) univ=μ univ := by
    simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ] using
      congrArg (fun m : Measure X => m univ) (hP i)
  have hEq : (P i⊓P j) univ = ∫⁻ x, ∑ k,H.mass k x ∂μ :=
    le_antisymm (finite_traceMixture_overlap_at_most_largestHead hp hP i j F H hj) hLower
  refine ⟨F,H,j,hj,by rw [overlapDistance,hMass,hEq],?_⟩
  intro k hk
  rw [overlapDistance,overlapDistance]
  apply sub_le_sub_left
  have hle := (finite_traceMixture_overlap_at_most_largestHead hp hP i k F H hk).trans_eq hEq.symm
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top (P i) univ)
    ((show P i⊓P j≤P i from inf_le_left) univ)) hle

include hp hP in
theorem finiteTraceMixture_one_iff (j : Y) :
    FiniteTraceMixture P p μ 1 (P j) ↔ EventTrace p (P j) := by
  constructor
  · rintro ⟨e,w,hw,hs,he⟩
    have hh : w 0=ᵐ[μ] (1 : X→ℝ≥0∞) := by
      filter_upwards [hs] with x hx
      simpa only [Fin.sum_univ_one,Pi.one_apply] using hx
    have hh' : (w 0∘p)=ᵐ[P (e 0).1] (1 : S→ℝ≥0∞) := by
      have hh'' : ∀ᵐ x ∂(P (e 0).1).map p, w 0 x = 1 := by
        rw [hP]; exact hh
      exact ae_of_ae_map hp.aemeasurable hh''
    have eq : P j=P (e 0).1 := by
      rw [he,Measure.sum_fintype,Fin.sum_univ_one,withDensity_congr_ae hh',withDensity_one]
    exact eq.symm ▸ (e 0).2
  · intro h
    let e : Fin 1→TraceLiftIndex P p := fun _ => ⟨j,h⟩
    refine ⟨e,fun _ _ => 1,fun _ => measurable_const,Eventually.of_forall (by simp),?_⟩
    rw [Measure.sum_fintype,Fin.sum_univ_one]
    exact withDensity_one.symm

#print axioms traceExposingFunctional_globally_maximal
#print axioms traceExtreme_weak_tendsto_iff_norm
#print axioms nearest_finite_traceMixture
#print axioms finiteTraceMixture_one_iff
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators SignedVariation Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

def tracePhysicalRows (P : Y→Measure S) [∀ j, IsFiniteMeasure (P j)] (p : S→X) :
    Set (signedGeneratedBand P) := range (fun e : TraceLiftIndex P p => signedPhysicalRow P e.1)

def traceBandPhysicalRows (P : Y→Measure S) [∀ j, IsFiniteMeasure (P j)] (p : S→X) :
    Set (signedGeneratedBand P) :=
  {z | ∃ i, CountablyGeneratedAC (traceLift P p) (P i) ∧ z=signedPhysicalRow P i}

include hp hP in
theorem signedPhysicalRow_dist_twice_overlap (i j : Y) :
    dist (signedPhysicalRow P i) (signedPhysicalRow P j)=2*overlapDistance (P i) (P j) := by
  have hm : (P i) univ=(P j) univ := by
    simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ] using
      congrArg (fun a : Measure X => a univ) ((hP i).trans (hP j).symm)
  rw [overlapDistance_eq_half_totalVariation _ _ hm,dist_eq_norm]
  change ‖(P i).toSignedMeasure-(P j).toSignedMeasure‖ =
    2 * ((((P i).toSignedMeasure-(P j).toSignedMeasure).totalVariation univ).toReal/2)
  rw [SignedVariation.norm_eq_value,SignedVariation.value]
  ring

/-- Nonnegative evaluation tests on the original measurable events recover
an actual positive measure, without imposing any countable-generation hypothesis. -/
theorem signedGeneratedBand_positive_realized (z : signedGeneratedBand P)
    (hz : ∀ A : Set S, MeasurableSet A → 0≤z.1 A) :
    ∃ (v : Measure S) (hFin : IsFiniteMeasure v), letI := hFin
      CountablyGeneratedAC P v ∧ z.1=v.toSignedMeasure := by
  let J := z.1.toJordanDecomposition
  let e := J.posPart
  have hSplit := signed_eq_diff_parts z.1
  have hj : J.negPart=0 := by
    obtain ⟨A,hA,hpos,hneg⟩ := J.mutuallySingular
    have hval := hz A hA
    rw [hSplit,sub_apply,Measure.toSignedMeasure_apply_measurable hA,
      Measure.toSignedMeasure_apply_measurable hA] at hval
    change 0 ≤ (J.posPart A).toReal-(J.negPart A).toReal at hval
    rw [hpos,ENNReal.toReal_zero,zero_sub,neg_nonneg] at hval
    have hzero : J.negPart A=0 := (ENNReal.toReal_eq_zero_iff _).mp
      (le_antisymm hval ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top _ _)
    apply Measure.measure_univ_eq_zero.mp
    rw [← Set.union_compl_self A,measure_union disjoint_compl_right hA.compl,hzero,hneg,add_zero]
  letI : IsFiniteMeasure e := inferInstanceAs (IsFiniteMeasure J.posPart)
  refine ⟨e,inferInstance,((signed_parts_sum P _).mp z.2).1,?_⟩
  simpa [e,hj,J] using hSplit

include hp hP hFull in
theorem traceBandPhysicalRows_normClosed_convex :
    IsClosed (traceBandPhysicalRows P p) ∧ Convex ℝ (traceBandPhysicalRows P p) := by
  let A := sourceBandProjectionArrow P (traceLift P p)
  have hNorm (z : signedGeneratedBand P) : ‖A.toSignedLinear z‖≤1*‖z‖ := by
    rw [one_mul]
    change (‖(A.toSignedLinear z).1‖ : ℝ)≤‖z.1‖
    rw [SignedVariation.norm_eq_value,SignedVariation.norm_eq_value]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (A.signedVal_totalVariation_le
      (fun a _ _ => finiteBandPart_le _ a univ) z)
  let K := A.toSignedLinear.mkContinuous 1 hNorm
  let H : Set (signedGeneratedBand P) :=
    (⋂ U : {U : Set S // MeasurableSet U}, {z | 0≤signedEventContinuousLinear U.2 z}) ∩
    (⋂ B : {B : Set X // MeasurableSet B},
      {z | signedEventContinuousLinear (hp B.2) z=μ.real B.1}) ∩
    {z | K z=z}
  have hH : IsClosed H := by
    apply IsClosed.inter
    · apply IsClosed.inter
      · exact isClosed_iInter fun U => isClosed_le continuous_const
          (signedEventContinuousLinear U.2).continuous
      · exact isClosed_iInter fun B => isClosed_eq
          (signedEventContinuousLinear (hp B.2)).continuous continuous_const
    · exact isClosed_eq K.continuous continuous_id
  have hG (a : Measure S) [IsFiniteMeasure a] (h : CountablyGeneratedAC P a) :
      K ⟨a.toSignedMeasure,signed_toSignedMeasure_mem P a h⟩ =
      ⟨a.toSignedMeasure,signed_toSignedMeasure_mem P a h⟩ ↔ CountablyGeneratedAC (traceLift P p) a := by
    letI := A.finite a h
    have hh := A.signedVal_positive a h
    constructor
    · intro ha
      have he : (finiteBandPart (traceLift P p) a).toSignedMeasure=a.toSignedMeasure := by
        have e := congrArg Subtype.val ha
        change A.signedVal _=a.toSignedMeasure at e
        rw [hh] at e
        exact e
      have he' := finite_toSignedMeasure_injective he
      exact he' ▸ finiteBandPart_mem _ _
    · intro ha
      apply Subtype.ext
      change A.signedVal _=a.toSignedMeasure
      rw [hh]
      exact finite_signed_conversion_congr (le_antisymm (finiteBandPart_le _ _) (finiteBandPart_greatest _ ha le_rfl))
  have eq : traceBandPhysicalRows P p=H := by
    ext z
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨⟨mem_iInter.mpr fun U => ?_,mem_iInter.mpr fun B => ?_⟩,?_⟩
      · change 0≤(P j).toSignedMeasure U.1
        rw [Measure.toSignedMeasure_apply_measurable U.2]
        exact ENNReal.toReal_nonneg
      · change (P j).toSignedMeasure (p ⁻¹' B.1)=μ.real B.1
        rw [Measure.toSignedMeasure_apply_measurable (hp B.2),Measure.real_def,← Measure.map_apply hp B.2,hP]
        rfl
      · exact (hG (P j) (CountablyGeneratedAC.generator P j)).2 hj
    · intro hz
      obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hz
      obtain ⟨a,ha,hGen,hZA⟩ := signedGeneratedBand_positive_realized z
        (fun A hA => mem_iInter.mp h₁ ⟨A,hA⟩)
      letI := ha
      have haM : a.map p=μ := by
        ext B hB
        have hE := mem_iInter.mp h₂ ⟨B,hB⟩
        change z.1 (p ⁻¹' B)=μ.real B at hE
        rw [hZA,Measure.toSignedMeasure_apply_measurable (hp hB),Measure.real_def,← Measure.map_apply hp hB] at hE
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hE
      have hZ : z=(⟨a.toSignedMeasure,signed_toSignedMeasure_mem P a hGen⟩ : signedGeneratedBand P) :=
        Subtype.ext hZA
      obtain ⟨j,hj⟩ := hFull a hGen haM
      have hg : CountablyGeneratedAC (traceLift P p) a := (hG a hGen).mp (hZ ▸ h₃)
      exact ⟨j,hj.symm ▸ hg,hZ.trans (Subtype.ext (finite_signed_conversion_congr hj.symm))⟩
  refine ⟨eq.symm ▸ hH,?_⟩
  rw [eq]
  intro u hu v hv a b ha hb hab
  obtain ⟨⟨hU₁,hU₂⟩,hU₃⟩ := hu
  obtain ⟨⟨hV₁,hV₂⟩,hV₃⟩ := hv
  refine ⟨⟨mem_iInter.mpr (fun A => ?_),mem_iInter.mpr (fun B => ?_)⟩,?_⟩
  · have h₁ : 0≤signedEventContinuousLinear A.2 u := mem_iInter.mp hU₁ A
    have h₂ : 0≤signedEventContinuousLinear A.2 v := mem_iInter.mp hV₁ A
    change 0≤signedEventContinuousLinear A.2 (a•u+b•v)
    rw [map_add,map_smul,map_smul]
    exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
  · have h₁ : signedEventContinuousLinear (hp B.2) u=μ.real B.1 := mem_iInter.mp hU₂ B
    have h₂ : signedEventContinuousLinear (hp B.2) v=μ.real B.1 := mem_iInter.mp hV₂ B
    change signedEventContinuousLinear (hp B.2) (a•u+b•v)=μ.real B.1
    rw [map_add,map_smul,map_smul,h₁,h₂,smul_eq_mul,smul_eq_mul,← add_mul,hab,one_mul]
  · change K (a•u+b•v)=a•u+b•v
    rw [map_add,map_smul,map_smul,show K u=u from hU₃,show K v=v from hV₃]

#print axioms traceBandPhysicalRows_normClosed_convex
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators SignedVariation Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

theorem naturalSlots {m N : ℕ} (c : Fin m→ℕ) (hc : ∑ i,c i≤N) :
    ∃ a : Fin N→ℕ, ∀ i : Fin m,
      c i≤∑ k : Fin N, if a k=i.val then (1:ℕ) else 0 := by
  classical
  let V := Σ i : Fin m, Fin (c i)
  have hC : Fintype.card V=∑ i, c i := by simp [V,Fintype.card_sigma]
  let e : V↪ Fin N := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb (hC.symm ▸ hc))
  let a (k : Fin N) : ℕ := if he : k∈range e then (Classical.choose he).1.val else m
  have hp (v : V) : a (e v)=v.1.val := by
    have he : e v∈range e := mem_range_self _
    rw [show a (e v) = (Classical.choose he).1.val from dite_eq_left he,
      e.injective (Classical.choose_spec he)]
  refine ⟨a,fun i => ?_⟩
  let I := {k : Fin N // a k=i.val}
  have hI : Fintype.card I = ∑ k : Fin N, if a k=i.val then (1:ℕ) else 0 := by
    rw [Finset.sum_boole, Fintype.card_subtype]
    rfl
  rw [← hI,← Fintype.card_fin (c i)]
  exact Fintype.card_le_of_injective (fun k : Fin (c i) => (⟨e ⟨i,k⟩,hp ⟨i,k⟩⟩ : I))
    (fun a b h => by
      have eq := e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2)

theorem jointly_measurable_naturalSlots {m N : ℕ} (c : X→Fin m→ℕ) (hc : Measurable c)
    (hN : ∀ x, ∑ i,c x i≤N) :
    ∃ a : Fin N→X→ℕ, (∀ k, Measurable (a k)) ∧
      ∀ x (i : Fin m), c x i≤∑ k : Fin N, if a k x=i.val then (1:ℕ) else 0 := by
  classical
  let s (v : Fin m→ℕ) : Fin N→ℕ :=
    if h : ∑ i,v i≤N then Classical.choose (naturalSlots v h) else fun _ => m
  have hs (k : Fin N) : Measurable (fun u => s u k) :=
    measurable_of_countable _
  refine ⟨fun k x => s (c x) k,fun k => (hs k).comp hc,?_⟩
  intro x i
  have he := Classical.choose_spec (naturalSlots (c x) (hN x)) i
  change c x i≤∑ k : Fin N, if s (c x) k=i.val then 1 else 0
  rwa [show s (c x)=Classical.choose (naturalSlots (c x) (hN x)) from dite_eq_left (hN x)]

theorem measurable_natFloor_nonnegative (f : X→ℝ) (hf : Measurable f) (hn : ∀ x, 0≤f x) :
    Measurable (fun x => ⌊f x⌋₊) := by
  apply measurable_to_countable'
  intro j
  have he : (fun x => ⌊f x⌋₊) ⁻¹' {j} = {x | (j:ℝ)≤f x} ∩ {x | f x<(j:ℝ)+1} := by
    ext x
    exact Nat.floor_eq_iff (hn x)
  rw [he]
  exact (measurableSet_le measurable_const hf).inter (measurableSet_lt hf measurable_const)

theorem finite_toSignedMeasure_sum {ι : Type*} [Fintype ι] (v : ι→Measure S)
    [∀ j, IsFiniteMeasure (v j)] :
    (∑ j,v j).toSignedMeasure=∑ j,(v j).toSignedMeasure := by
  classical
  ext A hA
  simp only [Measure.toSignedMeasure_apply_measurable hA,Measure.real_def,Measure.finsetSum_apply _ _ _,
    FunLike.coe_sum,Finset.sum_apply]
  rw [ENNReal.toReal_sum (fun j _ => measure_ne_top (v j) A)]

include hp hP hFull in
theorem constant_average_of_traces {N : ℕ} (hN : 0<N) (e : Fin N→TraceLiftIndex P p) :
    ∃ i, P i=Measure.sum (fun k => ((N : ℝ≥0∞)⁻¹) • P (e k).1) ∧
      signedPhysicalRow P i ∈ convexHull ℝ (tracePhysicalRows P p) := by
  let c : ℝ≥0 := ((N : ℝ≥0∞)⁻¹).toNNReal
  have hnz : (N : ℝ≥0∞)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hc : (c : ℝ≥0∞) = ((N : ℝ≥0∞)⁻¹) := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hnz)
  let v := Measure.sum (fun k => ((N : ℝ≥0∞)⁻¹) • P (e k).1)
  have hV : FiniteTraceMixture P p μ N v := by
    refine ⟨e,fun _ _ => (N : ℝ≥0∞)⁻¹,fun _ => measurable_const,Eventually.of_forall (fun x => ?_),?_⟩
    · have hne : (N : ℝ≥0∞)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
      simp [Finset.sum_const, nsmul_eq_mul,ENNReal.mul_inv_cancel hne (by simp)]
    · simp only [Function.comp_def,withDensity_const]; rfl
  have hm := hV.marginal hp hP
  letI : IsFiniteMeasure v := measure_solidHull_finite hp hm.le
  obtain ⟨j,hj⟩ := hFull v
    (hV.in_trace_band.of_generators (fun e => CountablyGeneratedAC.generator P e.1)) hm
  refine ⟨j,hj,?_⟩
  have he : signedPhysicalRow P j = ∑ k : Fin N, (c:ℝ) • signedPhysicalRow P (e k).1 := by
    apply Subtype.ext
    change (P j).toSignedMeasure=((∑ k : Fin N, (c:ℝ) • signedPhysicalRow P (e k).1).1)
    have heq : v=(∑ k : Fin N, c • P (e k).1) := by
      dsimp only [v]
      rw [Measure.sum_fintype,← hc]; rfl
    calc
      _ = (∑ k : Fin N, c • P (e k).1).toSignedMeasure := finite_signed_conversion_congr (hj.trans heq)
      _ = _ := by
        rw [finite_toSignedMeasure_sum]
        simp only [Measure.toSignedMeasure_smul,Submodule.coe_sum,Submodule.coe_smul]
        rfl
  rw [he]
  apply (convex_convexHull ℝ (tracePhysicalRows P p)).sum_mem
  · exact fun k hk => NNReal.coe_nonneg c
  · have hn : (N : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
    have hcR := congrArg ENNReal.toReal hc
    simp only [ENNReal.coe_toReal,ENNReal.toReal_inv,ENNReal.toReal_natCast] at hcR
    simp [hcR,Finset.sum_const,nsmul_eq_mul,hn]
  · exact fun k hk => subset_convexHull ℝ _ ⟨e k,rfl⟩

#print axioms constant_average_of_traces
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators SignedVariation Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 870000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP in
theorem chart_head_mass (i : Y) (F : TraceFragmentDensityChart P p (P i)) {m : ℕ} :
    (∫⁻ x, ∑ j : Fin m, F.mass j.1 x ∂μ) =
      ∑ j ∈ Finset.range m, ((P i).restrict (F.fragments.carrier j)) univ := by
  rw [lintegral_finsetSum _ (fun j _ => F.measurable_mass j.1)]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∫⁻ x, F.mass j x ∂μ)]
  apply Finset.sum_congr rfl
  intro j hj
  have hM : μ.withDensity (F.mass j)=((P i).restrict (F.fragments.carrier j)).map p := by
    rw [← hP (F.fragments.source j).1,← map_withDensity_pullback_exact hp _ (F.measurable_mass j),
      F.actual_mass]
  rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,hM,
      Measure.map_apply hp MeasurableSet.univ,preimage_univ]

include hp hP hFull in
theorem approximate_traceBandOverlap_by_average (i : Y) (F : TraceFragmentDensityChart P p (P i))
    (m N : ℕ) (hN : 0<N) :
    ∃ j : Y, signedPhysicalRow P j ∈ convexHull ℝ (tracePhysicalRows P p) ∧
      (∫⁻ x, ∑ k : Fin m, F.mass k.1 x ∂μ) ≤
        (P i⊓P j) univ + ((m:ℝ≥0∞)*(N:ℝ≥0∞)⁻¹)*(μ univ) := by
  classical
  let c (x : X) (q : Fin m) := ⌊(N:ℝ)*(F.mass q.1 x).toReal⌋₊
  have hcM : Measurable c := measurable_pi_iff.mpr fun q =>
    measurable_natFloor_nonnegative _ (measurable_const.mul (F.measurable_mass q.1).ennreal_toReal)
      (fun _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  have hUnit (x : X) (q : ℕ) : F.mass q x≤1 :=
    (ENNReal.le_tsum q).trans (F.sum_le_one x)
  have hFin (x : X) (q : ℕ) : F.mass q x≠⊤ := ne_top_of_le_ne_top (by simp) (hUnit x q)
  have hnz : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hIn : (N:ℝ≥0∞)⁻¹≠⊤ := ENNReal.inv_ne_top.mpr hnz
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  let b (q : Fin m) (x : X) : ℝ≥0∞ := (c x q:ℝ≥0∞)*(N:ℝ≥0∞)⁻¹
  have hFloor x q : (c x q:ℝ)≤(N:ℝ)*(F.mass q.1 x).toReal :=
    Nat.floor_le (mul_nonneg hN'.le ENNReal.toReal_nonneg)
  have hbFin x q : b q x≠⊤ := ENNReal.mul_ne_top (by simp) hIn
  have hbReal x q : (b q x).toReal=(c x q:ℝ)/(N:ℝ) := by
    simp [b,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  have hbLo (x : X) (q : Fin m) : b q x≤F.mass q.1 x := by
    apply (ENNReal.toReal_le_toReal (hbFin x q) (hFin x q.1)).mp
    rw [hbReal,div_le_iff₀ hN']
    exact (hFloor x q).trans_eq (mul_comm _ _)
  have hbHi (x : X) (q : Fin m) : F.mass q.1 x≤b q x+(N:ℝ≥0∞)⁻¹ := by
    have h := Nat.lt_floor_add_one ((N:ℝ)*(F.mass q.1 x).toReal)
    apply (ENNReal.toReal_le_toReal (hFin x q.1) (ENNReal.add_ne_top.2 ⟨hbFin x q,hIn⟩)).mp
    rw [ENNReal.toReal_add (hbFin x q) hIn,hbReal,ENNReal.toReal_inv,ENNReal.toReal_natCast,
      ← one_div,← add_div,le_div_iff₀ hN']
    exact h.le.trans_eq' (mul_comm _ _)
  have hChart (x : X) : (∑ q : Fin m, F.mass q.1 x)≤1 := by
    calc
      _ = ∑ q ∈ Finset.range m,F.mass q x := Fin.sum_univ_eq_sum_range ..
      _ ≤ ∑' q, F.mass q x := ENNReal.sum_le_tsum _
      _ ≤ 1 := F.sum_le_one x
  have hCount (x : X) : ∑ q,c x q≤N := by
    have ht : (∑ q : Fin m, (F.mass q.1 x).toReal)≤1 := by
      rw [← ENNReal.toReal_sum (fun j _ => hFin x j.1)]
      exact ENNReal.toReal_mono (by simp) (hChart x)
    have he : (∑ q, (c x q:ℝ))≤(N:ℝ) := by
      calc
        _ ≤ ∑ q : Fin m,(N:ℝ)*(F.mass q.1 x).toReal :=
          Finset.sum_le_sum (fun q _ => hFloor x q)
        _ = (N:ℝ)*∑ q : Fin m,(F.mass q.1 x).toReal := (Finset.mul_sum _ _ _).symm
        _ ≤ (N:ℝ) := (mul_le_mul_of_nonneg_left ht hN'.le).trans_eq (mul_one _)
    exact_mod_cast he
  obtain ⟨α,hα,hαc⟩ := jointly_measurable_naturalSlots c hcM hCount
  let e := F.fragments.source
  choose d hd using fun k => countableTracePasting_exact hp hP hFull e (α k) (hα k)
  obtain ⟨j,hj,hjCo⟩ := constant_average_of_traces hp hP hFull hN d
  let v := Measure.sum (fun q : Fin m => (P (e q.1).1).withDensity (b q∘p))
  let g (q : ℕ) (x : X) : ℝ≥0∞ :=
    ∑ k : Fin N, if α k x=q then (N:ℝ≥0∞)⁻¹ else 0
  have hBg (x : X) (q : Fin m) : b q x≤g q.1 x := by
    have ha := hαc x q
    have h' : (c x q:ℝ≥0∞)≤∑ k : Fin N, (if α k x=q.1 then (1:ℝ≥0∞) else 0) := by
      exact_mod_cast ha
    have he : (c x q:ℝ≥0∞)*(N:ℝ≥0∞)⁻¹≤
        (∑ k : Fin N, (if α k x=q.1 then (1:ℝ≥0∞) else 0))*(N:ℝ≥0∞)⁻¹ := by gcongr
    rw [Finset.sum_mul] at he
    simpa [b,g,ite_mul] using he
  have hJ : P j=Measure.sum (fun q : ℕ => (P (e q).1).withDensity (g q∘p)) := by
    rw [hj,← weighted_head_recombination hp α hα (fun _ _ => (N:ℝ≥0∞)⁻¹)
      (fun _ => measurable_const) (fun q => P (e q).1) (fun k => P (d k).1) hd]
    simp only [Function.comp_def,withDensity_const]
  have hRestr (q : Fin m) :
      (P (e q.1).1).withDensity (b q∘p) ≤ (P i).restrict (F.fragments.carrier q.1) := by
    rw [← F.actual_mass q.1]
    exact withDensity_mono (Eventually.of_forall fun s => hbLo (p s) q)
  have hV₁ : v≤P i := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.sum_apply _ hA]
    calc
      _ ≤ ∑' q : Fin m, ((P i).restrict (F.fragments.carrier q.1)) A :=
        ENNReal.tsum_le_tsum (fun q => hRestr q A)
      _ ≤ (∑' q : ℕ, ((P i).restrict (F.fragments.carrier q)) A) := by
        rw [tsum_fintype,Fin.sum_univ_eq_sum_range (fun q => ((P i).restrict (F.fragments.carrier q)) A)]
        exact ENNReal.sum_le_tsum _
      _ = (finiteBandPart (traceLift P p) (P i)) A := by
        rw [← F.fragments.exact_projection,Measure.sum_apply _ hA]
      _ ≤ (P i) A := finiteBandPart_le _ _ _
  have hV₂ : v≤P j := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.sum_apply _ hA,hJ,Measure.sum_apply _ hA]
    calc
      _ ≤ ∑' q : Fin m, ((P (e q.1).1).withDensity (g q.1∘p)) A :=
        ENNReal.tsum_le_tsum (fun q => withDensity_mono (Eventually.of_forall fun s => hBg (p s) q) A)
      _ ≤ _ := by
        rw [tsum_fintype,Fin.sum_univ_eq_sum_range (fun q => ((P (e q).1).withDensity (g q∘p)) A)]
        exact ENNReal.sum_le_tsum _
  have hbM (q : Fin m) : Measurable (b q) :=
    ((measurable_of_countable (fun t : ℕ => (t:ℝ≥0∞))).comp ((measurable_pi_apply q).comp hcM)).mul
      measurable_const
  have hvm : v univ=∫⁻ x, ∑ q,b q x ∂μ := by
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,
      lintegral_finsetSum _ (fun q _ => hbM q)]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,
      ← hP (e q.1).1,← map_withDensity_pullback_exact hp _ (hbM q),
      Measure.map_apply hp MeasurableSet.univ,preimage_univ]
  refine ⟨j,hjCo,?_⟩
  have hBound : ∀ x, (∑ q : Fin m,F.mass q.1 x)≤∑ q,b q x + ((m:ℝ≥0∞)*(N:ℝ≥0∞)⁻¹) := by
    intro x
    calc
      _ ≤ ∑ q : Fin m, (b q x+(N:ℝ≥0∞)⁻¹) := Finset.sum_le_sum (fun q _ => hbHi x q)
      _ = _ := by simp [Finset.sum_add_distrib,nsmul_eq_mul]
  have hInt := lintegral_mono (μ := μ) hBound
  rw [lintegral_add_right _ measurable_const,lintegral_const,← hvm] at hInt
  exact hInt.trans (add_le_add_left (le_inf hV₁ hV₂ univ) _)

#print axioms approximate_traceBandOverlap_by_average
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators SignedVariation Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 750000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem trace_normClosedConvexHull_eq_traceBandRows (e₀ : TraceLiftIndex P p) :
    closure (convexHull ℝ (tracePhysicalRows P p))=traceBandPhysicalRows P p := by
  have ⟨hClosed,hConvex⟩ := traceBandPhysicalRows_normClosed_convex hp hP hFull
  apply le_antisymm
  · apply closure_minimal (convexHull_min ?_ hConvex) hClosed
    rintro _ ⟨e,rfl⟩
    exact ⟨e.1,CountablyGeneratedAC.generator (traceLift P p) e,rfl⟩
  · rintro _ ⟨i,hi,rfl⟩
    obtain ⟨F⟩ := traceFragmentDensityChart_exists hp hP i e₀
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let u (q : ℕ) := ((P i).restrict (F.fragments.carrier q)) univ
    have hBand : finiteBandPart (traceLift P p) (P i)=P i :=
      le_antisymm (finiteBandPart_le _ _) (finiteBandPart_greatest _ hi le_rfl)
    have hU : (∑' q,u q)=(P i) univ := by
      rw [← hBand,← F.fragments.exact_projection,Measure.sum_apply _ MeasurableSet.univ]
    have hv : Tendsto (fun m => (∑ q ∈ Finset.range m,u q).toReal) atTop (𝓝 ((P i) univ).toReal) := by
      have ht := ENNReal.tendsto_nat_tsum u
      rw [hU] at ht
      exact (ENNReal.tendsto_toReal (measure_ne_top (P i) univ)).comp ht
    have hε' : ((P i) univ).toReal-ε/4 < ((P i) univ).toReal := by linarith
    have hConst : Tendsto (fun _ : ℕ => ((P i) univ).toReal-ε/4) atTop
        (𝓝 (((P i) univ).toReal-ε/4)) := tendsto_const_nhds
    obtain ⟨m,hm⟩ := (hConst.eventually_lt hv hε').exists
    obtain ⟨N,hN⟩ := exists_nat_gt (max (0:ℝ) (4*(m:ℝ)*(μ univ).toReal/ε))
    have hN' : 0<N := by exact_mod_cast ((le_max_left _ _).trans_lt hN)
    have hNr : (0:ℝ)<N := by exact_mod_cast hN'
    obtain ⟨j,hj,hMass⟩ := approximate_traceBandOverlap_by_average hp hP hFull i F m N hN'
    refine ⟨signedPhysicalRow P j,hj,?_⟩
    rw [signedPhysicalRow_dist_twice_overlap hp hP,overlapDistance]
    have hδ : (P i⊓P j) univ≠⊤ :=
      ne_top_of_le_ne_top (measure_ne_top (P i) univ) ((show P i⊓P j≤P i from inf_le_left) univ)
    have hNz : (N:ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt hN'
    have ht : ((m:ℝ≥0∞)*(N:ℝ≥0∞)⁻¹)*(μ univ)≠⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hNz))
        (measure_ne_top μ univ)
    have hUpper := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hδ,ht⟩) hMass
    rw [chart_head_mass hp hP,ENNReal.toReal_add hδ ht] at hUpper
    have hLoss : (((m:ℝ≥0∞)*(N:ℝ≥0∞)⁻¹)*(μ univ)).toReal < ε/4 := by
      simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
      have hmN := (le_max_right (0:ℝ) (4*(m:ℝ)*(μ univ).toReal/ε)).trans_lt hN
      have hmN' := (div_lt_iff₀ hε).mp hmN
      calc
        (m:ℝ)*(N:ℝ)⁻¹*(μ univ).toReal = ((m:ℝ)*(μ univ).toReal)/(N:ℝ) := by
          rw [div_eq_mul_inv]; ring
        _ < ε/4 := (div_lt_iff₀ hNr).mpr (by linarith)
    linarith

include hp hP hFull in
theorem printed_best_approximations_geometry (e₀ : TraceLiftIndex P p) :
    (∀ i n, ∃ (F : TraceFragmentDensityChart P p (P i))
      (H : LargestFiniteWeightHead F.mass (n+1)) (j : Y),
        FiniteTraceMixture P p μ (n+1) (P j) ∧
        overlapDistance (P i) (P j) = (μ univ).toReal-(∫⁻ x, ∑ k,H.mass k x ∂μ).toReal ∧
        ∀ k, FiniteTraceMixture P p μ (n+1) (P k) →
          overlapDistance (P i) (P j)≤overlapDistance (P i) (P k)) ∧
    (closure (convexHull ℝ (tracePhysicalRows P p))=traceBandPhysicalRows P p) ∧
    (∀ i, ∃ j, CountablyGeneratedAC (traceLift P p) (P j) ∧
      overlapDistance (P i) (P j) = ((finiteBandRest (traceLift P p) (P i)) univ).toReal ∧
      ∀ k, CountablyGeneratedAC (traceLift P p) (P k) →
          overlapDistance (P i) (P j)≤overlapDistance (P i) (P k)) ∧
    (∀ j, FiniteTraceMixture P p μ 1 (P j) ↔ AffineExtremeLift (range P) (P j)) ∧
    (∀ (e : TraceLiftIndex P p) (j : Y),
      overlapDistance (P j) (P e.1) =
        (μ univ).toReal-(finiteBandPart (fun _ : Unit => P e.1) (P j)).real univ) := by
  refine ⟨fun i n => nearest_finite_traceMixture hp hP hFull i e₀ n,
    trace_normClosedConvexHull_eq_traceBandRows hp hP hFull e₀,
    fun i => nearest_traceBandLift hp hP hFull i e₀,
    fun j => (finiteTraceMixture_one_iff hp hP j).trans
      (actualLift_affineExtreme_iff_trace hp hP hFull j).symm,?_⟩
  intro e j
  rw [deterministic_extreme_exposes_halfTV hp hP e,traceExposingFunctional_value]

#print axioms trace_normClosedConvexHull_eq_traceBandRows
#print axioms printed_best_approximations_geometry
#print axioms traceExtreme_strongly_exposed
#print axioms traceExtreme_weak_tendsto_iff_norm
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators SignedVariation Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 760000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP in
theorem traceResidual_is_one_minus_row_masses (i : Y)
    (F : TraceFragmentDensityChart P p (P i)) :
    (finiteBandRest (traceLift P p) (P i)).map p =
      μ.withDensity (fun x => 1-∑' q, F.mass q x) := by
  let G := traceLift P p
  let a := finiteBandPart G (P i)
  let b := finiteBandRest G (P i)
  let t (x : X) := ∑' q, F.mass q x
  let r (x : X) := 1-t x
  have ht : Measurable t := Measurable.tsum F.measurable_mass
  have hr : Measurable r := measurable_const.sub ht
  have htm : μ.withDensity t=a.map p := by
    have e : (∑' q,F.mass q)=t := funext fun x =>
      Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)
    rw [← e,withDensity_tsum F.measurable_mass]
    have h (j : ℕ) : μ.withDensity (F.mass j) = ((P i).restrict (F.fragments.carrier j)).map p := by
      rw [← hP (F.fragments.source j).1,← map_withDensity_pullback_exact hp _ (F.measurable_mass j),
        F.actual_mass]
    simp only [h]
    rw [← Measure.map_sum hp.aemeasurable,F.fragments.exact_projection]
  have hsum : b.map p + a.map p = μ := by
    rw [add_comm,← Measure.map_add _ _ hp,finiteBandPart_add_rest,hP]
  have hsum' : μ.withDensity r + a.map p=μ := by
    rw [← htm,← withDensity_add_left hr t]
    have he : r+t=(1 : X→ℝ≥0∞) := funext fun x => tsub_add_cancel_of_le (F.sum_le_one x)
    rw [he,withDensity_one]
  letI : IsFiniteMeasure (a.map p) := isFiniteMeasure_of_le _
    ((Measure.map_mono (finiteBandPart_le G (P i)) hp).trans_eq (hP i))
  exact le_antisymm (finite_measure_add_le_cancel_right (hsum.trans hsum'.symm).le)
    (finite_measure_add_le_cancel_right (hsum'.trans hsum.symm).le)

include hp hP in
theorem traceResidual_mass_is_integral (i : Y) (F : TraceFragmentDensityChart P p (P i)) :
    (finiteBandRest (traceLift P p) (P i)) univ = ∫⁻ x, (1-∑' q, F.mass q x) ∂μ := by
  have hv := traceResidual_is_one_minus_row_masses hp hP i F
  have h := congrArg (fun a : Measure X => a univ) hv
  rwa [Measure.map_apply hp MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at h

include hp hP hFull in
theorem nearest_finite_traceMixture_fixed_chart (i : Y) (F : TraceFragmentDensityChart P p (P i))
    (n : ℕ) (H : LargestFiniteWeightHead F.mass (n+1)) :
    ∃ j, FiniteTraceMixture P p μ (n+1) (P j) ∧
      (P i⊓P j) univ=(∫⁻ x, ∑ k,H.mass k x ∂μ) ∧
      ∀ k, FiniteTraceMixture P p μ (n+1) (P k) → (P i⊓P k) univ≤(P i⊓P j) univ := by
  obtain ⟨j,hj,hLower⟩ := finite_traceMixture_attains_largestHead_overlap_at_least hp hP hFull i F n H
  have hEq := le_antisymm (finite_traceMixture_overlap_at_most_largestHead hp hP i j F H hj) hLower
  exact ⟨j,hj,hEq,fun k hk => (finite_traceMixture_overlap_at_most_largestHead hp hP i k F H hk).trans_eq hEq.symm⟩

include hp hP hFull in
theorem largestTraceHead_integral_intrinsic (i : Y)
    (F G : TraceFragmentDensityChart P p (P i)) (n : ℕ)
    (H : LargestFiniteWeightHead F.mass (n+1)) (K : LargestFiniteWeightHead G.mass (n+1)) :
    (∫⁻ x, ∑ k,H.mass k x ∂μ)=(∫⁻ x, ∑ k,K.mass k x ∂μ) := by
  obtain ⟨j,hj,he,hm⟩ := nearest_finite_traceMixture_fixed_chart hp hP hFull i F n H
  obtain ⟨k,hk,hf,hn⟩ := nearest_finite_traceMixture_fixed_chart hp hP hFull i G n K
  rw [← he,← hf]
  exact le_antisymm (hn j hj) (hm k hk)

#print axioms traceResidual_mass_is_integral
#print axioms largestTraceHead_integral_intrinsic
end
end InvariantsAndUniversality.MeasureGeometry
