module
public import MetricDecoding
public import AffineProductRefinement
import all AffineProductRefinement
import all MeasureGeometry
import all Solution
public section
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

include hp in
theorem map_withDensity_pullback_exact (θ : Measure S) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (θ.withDensity (g ∘ p)).map p = (θ.map p).withDensity g := by
  ext C hC
  rw [Measure.map_apply hp hC,withDensity_apply _ (hp hC),withDensity_apply _ hC,setLIntegral_map hC hg hp]
  rfl

include hp in
/-- Physically fill any subbudget with the pullback of the unused base
marginal against one original lift. No choice of disintegration. -/
theorem exists_scaled_fill_exact [Nonempty Y] (hP : ∀ i, (P i).map p = μ)
    (c : ℝ≥0) {u : Measure S} [IsFiniteMeasure u]
    (hLe : u.map p ≤ (c : ℝ≥0∞) • μ) :
    ∃ w : Measure S, ∃ (_ : IsFiniteMeasure w), CountablyGeneratedAC P w ∧
      w.map p + u.map p = (c : ℝ≥0∞) • μ := by
  let m : Measure X := (c : ℝ≥0∞) • μ
  let r := m-u.map p
  let j : Y := Classical.choice inferInstance
  have hLm : m ≪ μ := Measure.smul_absolutelyContinuous
  have hrm : r ≤ m := Measure.sub_le
  have hr : r ≪ μ := (Measure.absolutelyContinuous_of_le hrm).trans hLm
  letI : IsFiniteMeasure m := by dsimp [m]; infer_instance
  letI : IsFiniteMeasure r := isFiniteMeasure_of_le m hrm
  let w := (P j).withDensity (r.rnDeriv μ ∘ p)
  have hw : w.map p = r := by rw [map_withDensity_pullback_exact hp _ (Measure.measurable_rnDeriv _ _), hP,
    Measure.withDensity_rnDeriv_eq _ _ hr]
  have hwFin : IsFiniteMeasure w := ⟨by
    have h := measure_lt_top r univ
    rw [← hw,Measure.map_apply hp MeasurableSet.univ,preimage_univ] at h
    exact h⟩
  obtain ⟨J,hJ,hAC⟩ := CountablyGeneratedAC.generator P j
  refine ⟨w,hwFin,⟨J,hJ,(withDensity_absolutelyContinuous _ _).trans hAC⟩,?_⟩
  rw [hw,Measure.sub_add_cancel_of_le hLe]

include hp in
/-- Physical same-fill direction of the exact lift gauge. -/
theorem liftGauge_fill_same_residual [Nonempty Y] (hP : ∀ i, (P i).map p = μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {c : ℝ≥0} (hc : c ≠ 0)
    {u v : Measure S} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v)
    (hm : u.map p = v.map p) (hLe : u.map p ≤ (c : ℝ≥0∞) • μ) :
    ∃ i j, (u.toSignedMeasure-v.toSignedMeasure) =
      c • ((P i).toSignedMeasure-(P j).toSignedMeasure) := by
  obtain ⟨w,hw,hAC,hwm⟩ := exists_scaled_fill_exact hp hP c hLe
  letI : IsFiniteMeasure w := hw
  let z := (c⁻¹ : ℝ≥0) • (w+u)
  let z' := (c⁻¹ : ℝ≥0) • (w+v)
  have hZ : z.map p = μ := by
    rw [Measure.map_smul _ hp.aemeasurable,Measure.map_add _ _ hp,hwm,ENNReal.smul_def,
      smul_smul,ENNReal.coe_inv hc,ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top,one_smul]
  have hZ' : z'.map p = μ := by
    rw [Measure.map_smul _ hp.aemeasurable,Measure.map_add _ _ hp,← hm,hwm,ENNReal.smul_def,
      smul_smul,ENNReal.coe_inv hc,ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top,one_smul]
  obtain ⟨i,hi⟩ := hFull z ((hAC.add hu).smul (↑(c⁻¹ : ℝ≥0))) hZ
  obtain ⟨j,hj⟩ := hFull z' ((hAC.add hv).smul (↑(c⁻¹ : ℝ≥0))) hZ'
  refine ⟨i,j,?_⟩
  rw [Measure.toSignedMeasure_congr hi,Measure.toSignedMeasure_congr hj]
  change _ = c • (((c⁻¹ : ℝ≥0) • (w+u)).toSignedMeasure-((c⁻¹ : ℝ≥0) • (w+v)).toSignedMeasure)
  rw [Measure.toSignedMeasure_smul,Measure.toSignedMeasure_smul]
  have hcc : (c : ℝ)*(↑(c⁻¹) : ℝ) = 1 := by exact_mod_cast mul_inv_cancel₀ hc
  simp only [NNReal.smul_def,smul_sub,smul_smul,hcc,one_smul,Measure.toSignedMeasure_add]
  abel

include hp in
theorem liftGauge_cover_necessary (hP : ∀ i, (P i).map p = μ)
    {c : ℝ≥0} {z : SignedMeasure S}
    (h : ∃ i j, z = c • ((P i).toSignedMeasure-(P j).toSignedMeasure)) :
    z.toJordanDecomposition.posPart.map p ≤ (c : ℝ≥0∞) • μ := by
  obtain ⟨i,j,rfl⟩ := h
  rw [SignedMeasure.toJordanDecomposition_smul,JordanDecomposition.smul_posPart,
    Measure.toJordanDecomposition_toSignedMeasure_sub,Measure.jordanDecompositionOfToSignedMeasureSub_posPart]
  have hmeas : (c • (P i - P j)).map p ≤ (c • P i).map p := by
    apply Measure.map_mono _ hp
    exact smul_mono_right c Measure.sub_le
  refine hmeas.trans_eq ?_
  rw [Measure.map_smul c hp.aemeasurable,hP,ENNReal.smul_def]

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

@[expose] def liftDifferenceSet (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] :
    Set (SignedMeasure S) :=
  range (fun (q : Y × Y) => (P q.1).toSignedMeasure - (P q.2).toSignedMeasure)

theorem liftDifferenceSpan_le_band :
    Submodule.span ℝ (liftDifferenceSet P) ≤ signedGeneratedBand P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact Submodule.sub_mem _ (signed_toSignedMeasure_mem _ _ (CountablyGeneratedAC.generator P i))
    (signed_toSignedMeasure_mem _ _ (CountablyGeneratedAC.generator P j))

include hp in
theorem signedMap_of_measure (θ : Measure S) [IsFiniteMeasure θ] :
    θ.toSignedMeasure.map p = (θ.map p).toSignedMeasure := by
  ext C hC
  simp only [VectorMeasure.map_apply _ hp hC,Measure.toSignedMeasure_apply_measurable (hp hC),
    Measure.toSignedMeasure_apply_measurable hC,measureReal_def,Measure.map_apply hp hC]

include hp in
theorem liftDifferenceSpan_le_marginalKer (hP : ∀ i, (P i).map p = μ) :
    Submodule.span ℝ (liftDifferenceSet P) ≤ (VectorMeasure.mapₗ p : SignedMeasure S →ₗ[ℝ] SignedMeasure X).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change ((P i).toSignedMeasure - (P j).toSignedMeasure) ∈ (VectorMeasure.mapₗ p : SignedMeasure S →ₗ[ℝ] SignedMeasure X).ker
  rw [LinearMap.mem_ker,map_sub,VectorMeasure.mapₗ_apply,VectorMeasure.mapₗ_apply,
    signedMap_of_measure hp,signedMap_of_measure hp,
    Measure.toSignedMeasure_congr (hP i),Measure.toSignedMeasure_congr (hP j),sub_self]

include hp in
theorem liftDifferenceSpan_Jordan_marginals (hP : ∀ i, (P i).map p = μ)
    {z : SignedMeasure S} (hz : z ∈ Submodule.span ℝ (liftDifferenceSet P)) :
    z.toJordanDecomposition.posPart.map p = z.toJordanDecomposition.negPart.map p := by
  let j := z.toJordanDecomposition
  have h : (VectorMeasure.mapₗ p : SignedMeasure S →ₗ[ℝ] SignedMeasure X) z = 0 :=
    LinearMap.mem_ker.mp (liftDifferenceSpan_le_marginalKer hp hP hz)
  have hzJ : j.posPart.toSignedMeasure-j.negPart.toSignedMeasure = z :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition z
  rw [← hzJ,map_sub,VectorMeasure.mapₗ_apply,VectorMeasure.mapₗ_apply,
    signedMap_of_measure hp,signedMap_of_measure hp,sub_eq_zero] at h
  apply le_antisymm
  · exact (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp (le_of_eq h)
  · exact (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp (le_of_eq h.symm)

include hp in
/-- The literal signed span gauge, in nonnegative scales. Both sides
refer to the same physical lift family, with no arbitrary total shift. -/
theorem liftDifference_exactGauge [Nonempty Y] (hP : ∀ i, (P i).map p = μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {z : SignedMeasure S}
    (hz : z ∈ Submodule.span ℝ (liftDifferenceSet P)) {c : ℝ≥0} (hc : c ≠ 0) :
    (∃ i j, z = c • ((P i).toSignedMeasure-(P j).toSignedMeasure)) ↔
      z.toJordanDecomposition.posPart.map p ≤ (c : ℝ≥0∞) • μ := by
  refine ⟨liftGauge_cover_necessary hp hP,?_⟩
  intro hLe
  have hs : CountablyGeneratedAC P z.totalVariation := liftDifferenceSpan_le_band hz
  have hu : CountablyGeneratedAC P z.toJordanDecomposition.posPart := hs.mono (by
    change _ ≤ _ + _
    exact Measure.le_add_right le_rfl)
  have hv : CountablyGeneratedAC P z.toJordanDecomposition.negPart := hs.mono (by
    change _ ≤ _ + _
    exact Measure.le_add_left le_rfl)
  obtain ⟨i,j,he⟩ := liftGauge_fill_same_residual hp hP hFull hc hu hv
    (liftDifferenceSpan_Jordan_marginals hp hP hz) hLe
  exact ⟨i,j,(SignedMeasure.toSignedMeasure_toJordanDecomposition z).symm.trans he⟩

#print axioms liftDifference_exactGauge
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
open scoped NNReal
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V}

def InScaledDifference (K : Set V) (c : ℝ) (z : V) : Prop :=
  ∃ x∈K, ∃ y∈K, z = c • (x-y)

def IsAffineBinarySwitch (K : Set V) (R : V →ₗ[ℝ] V) : Prop :=
  (∀ x, R (R x)=R x) ∧ ∀ ⦃x y⦄, x∈K → y∈K → R x+(y-R y)∈K

theorem affineBinarySwitch_scaledDifference (R : V →ₗ[ℝ] V) (hR : IsAffineBinarySwitch K R)
    {c : ℝ} {z : V} (hpx : InScaledDifference K c (R z))
    (hpy : InScaledDifference K c (z-R z)) : InScaledDifference K c z := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hpx
  obtain ⟨s,hs,t,ht,hst⟩ := hpy
  have h₁ : R z = c • (R x-R y) := by
    have e := congrArg R hxy
    simpa only [hR.1,map_smul,map_sub] using e
  let Q := LinearMap.id - R
  have h₂ : z-R z = c • ((s-R s)-(t-R t)) := by
    have e := congrArg Q hst
    change Q (z-R z) = Q (c • (s-t)) at e
    rw [map_smul,map_sub] at e
    simp only [Q,LinearMap.sub_apply,LinearMap.id_apply] at e
    rw [map_sub,hR.1,sub_self,sub_zero] at e
    convert e using 2
    abel
  refine ⟨_,hR.2 hx hs,_,hR.2 hy ht,?_⟩
  calc
    z = R z + (z-R z) := by abel
    _ = c • (R x-R y) + c • ((s-R s)-(t-R t)) := congrArg₂ (·+·) h₁ h₂
    _ = c • ((R x+(s-R s))-(R y+(t-R t))) := by rw [← smul_add]; congr 1; abel

theorem affineBinarySwitch_scaledDifference_iff (R : V →ₗ[ℝ] V)
    (hR : IsAffineBinarySwitch K R) {c : ℝ} {z : V} :
    InScaledDifference K c z ↔ InScaledDifference K c (R z) ∧ InScaledDifference K c (z-R z) := by
  refine ⟨?_,fun h => affineBinarySwitch_scaledDifference R hR h.1 h.2⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  constructor
  · refine ⟨_,hR.2 hx hx,_,hR.2 hy hx,?_⟩
    simp only [map_smul,map_sub]
    congr 1
    abel
  · refine ⟨_,hR.2 hx hx,_,hR.2 hx hy,?_⟩
    simp only [map_smul,map_sub,← smul_sub]
    congr 1
    abel

/-- Binary version of the printed commutation argument, useful before
choosing the other coordinates or their ambient presentation. -/
theorem affineBinarySwitch_commute (R S : V →ₗ[ℝ] V)
    (hR : IsAffineBinarySwitch K R) (hS : IsAffineBinarySwitch K S)
    (hK : HasNoTranslationSymmetry K) (h0 : 0 ∈ K)
    (hspan : Submodule.span ℝ K = ⊤) : R.comp S = S.comp R := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℝ K := by rw [hspan]; exact Submodule.mem_top
  apply Submodule.span_induction (p := fun z _ => R (S z)=S (R z)) _ _ _ _ hx
  · intro z hz
    have e₀ := projectionSwitch_cross_zero R S hK hR.1 (fun hx hy => hR.2 hx hy) (fun hx hy => hS.2 hx hy) h0 hz
    let Q := LinearMap.id - R
    have hQQ : ∀ z, Q (Q z)=Q z := by
      intro w
      simp [Q,map_sub,hR.1]
    have hQ : ∀ {x y}, x∈K → y∈K → Q x+(y-Q y)∈K := by
      intro x y hx hy
      rw [add_comm]
      simpa [Q] using hR.2 hy hx
    have e₁ := projectionSwitch_cross_zero Q S hK hQQ hQ (fun hx hy => hS.2 hx hy) h0 hz
    have e₁' : S (R z)-R (S (R z))=0 := by simpa [Q] using e₁
    rw [map_sub,map_sub,sub_eq_zero] at e₀
    exact e₀.trans (sub_eq_zero.mp e₁').symm
  · simp
  · intro a b _ _ ha hb
    simp [ha,hb]
  · intro a z _ hz
    simp [hz]

#print axioms affineBinarySwitch_scaledDifference_iff
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
variable {X : Type*} [MeasurableSpace X]

/-- Exact alternative for two complementary base measures. Either they
are actual measurable complementary restrictions, or a positive patch
has both base weights bounded away from one by the same positive gap. -/
theorem complementaryBase_fractional_dichotomy {μ a b : Measure X} [IsFiniteMeasure μ]
    (h : a+b=μ) :
    (∃ A : Set X, MeasurableSet A ∧ a=μ.restrict A ∧ b=μ.restrict Aᶜ) ∨
    ∃ B : Set X, MeasurableSet B ∧ μ B ≠ 0 ∧ ∃ t : ℝ≥0, t ≠ 0 ∧ t < 1 ∧
      a.restrict B ≤ (t : ℝ≥0∞) • μ ∧ b.restrict B ≤ (t : ℝ≥0∞) • μ := by
  classical
  have hA : a ≤ μ := h ▸ Measure.le_add_right le_rfl
  have hB : b ≤ μ := h ▸ Measure.le_add_left le_rfl
  letI : IsFiniteMeasure a := isFiniteMeasure_of_le μ hA
  letI : IsFiniteMeasure b := isFiniteMeasure_of_le μ hB
  let u := a.rnDeriv μ
  let v := b.rnDeriv μ
  have hu : Measurable u := Measure.measurable_rnDeriv _ _
  have hv : Measurable v := Measure.measurable_rnDeriv _ _
  have huA : μ.withDensity u = a := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hA)
  have hvB : μ.withDensity v = b := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hB)
  have hsum : ∀ᵐ x ∂μ, u x+v x=1 := by
    have e := Measure.rnDeriv_add a b μ
    rw [h] at e
    exact e.symm.trans (Measure.rnDeriv_self μ)
  let C := {x | max (u x) (v x) < 1}
  by_cases hC : μ C = 0
  · left
    let A := {x | u x = 1}
    have hAm : MeasurableSet A := (hu (measurableSet_singleton _))
    have hCo : ∀ᵐ x ∂μ, ¬ x∈C := ae_iff.mpr (by simpa using hC)
    have hVal : ∀ᵐ x ∂μ, u x = A.indicator 1 x ∧ v x = Aᶜ.indicator 1 x := by
      filter_upwards [hsum,hCo] with x hS hNot
      have hu1 : u x≤1 := hS ▸ le_self_add
      have hv1 : v x≤1 := hS ▸ le_add_self
      have hm : max (u x) (v x)=1 := le_antisymm (max_le hu1 hv1) (le_of_not_gt hNot)
      by_cases hx : x∈A
      · have e : u x=1 := hx
        have e' : v x=0 := (ENNReal.add_right_inj (a := 1) ENNReal.one_ne_top).mp (by simpa [e] using hS)
        simp [hx,e,e']
      · have e : u x≠1 := hx
        have e' : v x=1 := by
          rcases max_choice (u x) (v x) with k|k
          · exact False.elim (e (k.symm.trans hm))
          · exact k.symm.trans hm
        have e₀ : u x=0 := (ENNReal.add_left_inj (a := 1) ENNReal.one_ne_top).mp (by simpa [e'] using hS)
        simp [hx,e',e₀]
    refine ⟨A,hAm,?_,?_⟩
    · rw [← huA,withDensity_congr_ae (hVal.mono fun _ h => h.1),withDensity_indicator_one hAm]
    · rw [← hvB,withDensity_congr_ae (hVal.mono fun _ h => h.2),withDensity_indicator_one hAm.compl]
  · right
    let B (q : ℚ) := {x | max (u x) (v x) < ((q : ℝ).toNNReal : ℝ≥0∞) ∧
      ((q : ℝ).toNNReal : ℝ≥0∞) < 1}
    have e : C = ⋃ q, B q := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro hx
        obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hx
        exact ⟨q,h₁,h₂⟩
      · rintro ⟨q,h₁,h₂⟩
        exact h₁.trans h₂
    obtain ⟨q,hq⟩ : ∃ q, μ (B q) ≠ 0 := by
      by_contra! hZ
      exact hC (e ▸ measure_iUnion_null hZ)
    let t : ℝ≥0 := (q : ℝ).toNNReal
    obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hq
    have hLt : (t : ℝ≥0∞)<1 := hx.2
    have ht : t≠0 := by
      intro e
      have d : max (u x) (v x) < (t : ℝ≥0∞) := hx.1
      rw [e,ENNReal.coe_zero] at d
      exact not_lt_zero d
    have hBm : MeasurableSet (B q) := by
      have hEq : B q = {x | max (u x) (v x) < (t : ℝ≥0∞)} := by
        ext x
        change (_ ∧ (t : ℝ≥0∞) < 1) ↔ _
        exact and_iff_left hLt
      rw [hEq]
      exact measurableSet_lt (hu.max hv) measurable_const
    refine ⟨B q,hBm,hq,t,ht,ENNReal.coe_lt_coe.mp hLt,?_,?_⟩
    · rw [← huA,restrict_withDensity hBm,← withDensity_const]
      refine (withDensity_mono ?_).trans (by
        rw [withDensity_const,withDensity_const]
        exact smul_mono_right _ Measure.restrict_le_self)
      filter_upwards [ae_restrict_mem hBm] with x hx
      exact (le_max_left _ _).trans hx.1.le
    · rw [← hvB,restrict_withDensity hBm,← withDensity_const]
      refine (withDensity_mono ?_).trans (by
        rw [withDensity_const,withDensity_const]
        exact smul_mono_right _ Measure.restrict_le_self)
      filter_upwards [ae_restrict_mem hBm] with x hx
      exact (le_max_right _ _).trans hx.1.le

#print axioms complementaryBase_fractional_dichotomy
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

@[expose] def signedLiftSet (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] :
    Set (SignedMeasure S) := range (fun y => (P y).toSignedMeasure)

theorem measure_of_toSigned_eq (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (h : u.toSignedMeasure = v.toSignedMeasure) : u=v :=
  le_antisymm ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp (le_of_eq h))
    ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp (le_of_eq h.symm))

theorem jordan_pos_of_singular_difference {u v : Measure S} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (h : u ⟂ₘ v) : (u.toSignedMeasure-v.toSignedMeasure).toJordanDecomposition.posPart = u := by
  let J : JordanDecomposition S := ⟨u,v,h⟩
  exact congrArg JordanDecomposition.posPart (SignedMeasure.toJordanDecomposition_eq
    (j := J) (by rfl))

theorem restrict_of_zero_compl_finite (u : Measure S) {A : Set S} (hA : MeasurableSet A)
    (h : u Aᶜ = 0) : u.restrict A = u := by
  have h₁ := Measure.restrict_add_restrict_compl (μ := u) hA
  simpa [Measure.restrict_eq_zero.mpr h] using h₁

include hp in
theorem restrict_of_full_patch_marginal {u v θ : Measure S} [IsFiniteMeasure u]
    [IsFiniteMeasure v] [IsFiniteMeasure θ] {A : Set X} (hA : MeasurableSet A)
    (h : u+v=θ) (hu : u.map p = μ.restrict A) (hv : v.map p = μ.restrict Aᶜ) :
    u = θ.restrict (p ⁻¹' A) := by
  have hu0 : u (p ⁻¹' A)ᶜ = 0 := by
    rw [← preimage_compl,← Measure.map_apply hp hA.compl,hu,Measure.restrict_apply hA.compl,compl_inter_self]
    simp
  have hv0 : v (p ⁻¹' A) = 0 := by
    rw [← Measure.map_apply hp hA,hv,Measure.restrict_apply hA,inter_compl_self]
    simp
  rw [← h,Measure.restrict_add,Measure.restrict_eq_zero.mpr hv0,add_zero,
    restrict_of_zero_compl_finite _ (hp hA) hu0]

theorem liftDifference_on_cut {p : S → X} (hp : Measurable p) {μ : Measure X}
    [IsFiniteMeasure μ] (hP : ∀ y, (P y).map p = μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {A : Set X} (hA : MeasurableSet A) (i j : Y) :
    ∃ k, (P k).toSignedMeasure - (P j).toSignedMeasure =
      ((P i).toSignedMeasure-(P j).toSignedMeasure).restrict (p ⁻¹' A) := by
  let hF := generatedComplete_implies_paste P hp μ hP hFull
  have hA' : @MeasurableSet S (measurablePullbackBase hp).sigma (p ⁻¹' A) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
  obtain ⟨k,hk⟩ := hF _ hA' i j
  refine ⟨k,?_⟩
  rw [VectorMeasure.restrict_sub,VectorMeasure.restrict_toSignedMeasure (hp hA),VectorMeasure.restrict_toSignedMeasure (hp hA),
    Measure.toSignedMeasure_congr hk,Measure.toSignedMeasure_add]
  have e : (P j).toSignedMeasure = ((P j).restrict (p ⁻¹' A)).toSignedMeasure +
      ((P j).restrict (p ⁻¹' A)ᶜ).toSignedMeasure :=
    (Measure.toSignedMeasure_congr (Measure.restrict_add_restrict_compl (hp hA))).symm.trans
      (Measure.toSignedMeasure_add _ _)
  nth_rw 1 [e]
  abel

theorem scaledDifference_signedLiftSet_iff {z : SignedMeasure S} {c : ℝ≥0} :
    InScaledDifference (signedLiftSet P) (c : ℝ) z ↔
    ∃ i j, z = c • ((P i).toSignedMeasure-(P j).toSignedMeasure) := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,h⟩
    exact ⟨i,j,h⟩
  · rintro ⟨i,j,h⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,h⟩

include hp in
/-- Recognition at the singular test pair, using the exact scaled
difference body rather than an ambient density or disintegration. -/
theorem affineLiftSwitch_singular_pair (hP : ∀ i, (P i).map p = μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (R : SignedMeasure S →ₗ[ℝ] SignedMeasure S) (hR : IsAffineBinarySwitch (signedLiftSet P) R)
    (i j : Y) (hs : P i ⟂ₘ P j)
    (hComm : ∀ A, MeasurableSet A →
       R (((P i).toSignedMeasure-(P j).toSignedMeasure).restrict (p ⁻¹' A)) =
       (R ((P i).toSignedMeasure-(P j).toSignedMeasure)).restrict (p ⁻¹' A)) :
    ∃ A : Set X, MeasurableSet A ∧
      R ((P i).toSignedMeasure-(P j).toSignedMeasure) =
        ((P i).toSignedMeasure-(P j).toSignedMeasure).restrict (p ⁻¹' A) := by
  haveI : Nonempty Y := ⟨i⟩
  let z := (P i).toSignedMeasure-(P j).toSignedMeasure
  obtain ⟨k,hk⟩ := hR.2 (show (P i).toSignedMeasure ∈ signedLiftSet P from ⟨i,rfl⟩)
    (show (P j).toSignedMeasure ∈ signedLiftSet P from ⟨j,rfl⟩)
  obtain ⟨l,hl⟩ := hR.2 (show (P j).toSignedMeasure ∈ signedLiftSet P from ⟨j,rfl⟩)
    (show (P i).toSignedMeasure ∈ signedLiftSet P from ⟨i,rfl⟩)
  change (P k).toSignedMeasure = _ at hk
  change (P l).toSignedMeasure = _ at hl
  have hkl : P k+P l = P i+P j := by
    apply measure_of_toSigned_eq
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add,hk,hl]
    abel
  obtain ⟨C,hC,hjC,hiCc⟩ := hs.symm
  let u := (P k).restrict C
  let v := (P l).restrict C
  let w := (P k).restrict Cᶜ
  let r := (P l).restrict Cᶜ
  have huv : u+v=P i := by
    change (P k).restrict C + (P l).restrict C = _
    rw [← Measure.restrict_add,hkl,Measure.restrict_add,restrict_of_zero_compl_finite _ hC hiCc,
      Measure.restrict_eq_zero.mpr hjC,add_zero]
  have hwr : w+r=P j := by
    change (P k).restrict Cᶜ + (P l).restrict Cᶜ = _
    rw [← Measure.restrict_add,hkl,Measure.restrict_add,Measure.restrict_eq_zero.mpr hiCc,
      restrict_of_zero_compl_finite _ hC.compl (by simpa using hjC),zero_add]
  have huw : u+w=P k := Measure.restrict_add_restrict_compl hC
  have hvr : v+r=P l := Measure.restrict_add_restrict_compl hC
  have ha := congrArg (Measure.map p) huv
  rw [Measure.map_add _ _ hp,hP] at ha
  have hb := congrArg (Measure.map p) hwr
  rw [Measure.map_add _ _ hp,hP] at hb
  have hc := congrArg (Measure.map p) huw
  rw [Measure.map_add _ _ hp,hP] at hc
  have hd := congrArg (Measure.map p) hvr
  rw [Measure.map_add _ _ hp,hP] at hd
  have hur : u.map p = r.map p := (Measure.add_right_inj (w.map p) _ _).mp
    (by rw [add_comm (w.map p) (u.map p),hc,hb])
  have hvw : v.map p = w.map p := (Measure.add_right_inj (u.map p) _ _).mp (ha.trans hc.symm)
  have hRu : R z = u.toSignedMeasure-r.toSignedMeasure := by
    dsimp [z]
    rw [map_sub]
    have e₁ := finite_signed_conversion_congr huw
    have e₂ := finite_signed_conversion_congr hwr
    rw [Measure.toSignedMeasure_add] at e₁ e₂
    have ek : (P k).toSignedMeasure = R (P i).toSignedMeasure +
        ((P j).toSignedMeasure-R (P j).toSignedMeasure) := hk
    have he : R (P i).toSignedMeasure - R (P j).toSignedMeasure =
        (P k).toSignedMeasure-(P j).toSignedMeasure := by rw [ek]; abel
    rw [he,← e₁,← e₂]
    abel
  have hQv : z-R z = v.toSignedMeasure-w.toSignedMeasure := by
    have e₁ := finite_signed_conversion_congr huv
    have e₂ := finite_signed_conversion_congr hwr
    rw [Measure.toSignedMeasure_add] at e₁ e₂
    rw [hRu]
    dsimp [z]
    rw [← e₁,← e₂]
    abel
  rcases complementaryBase_fractional_dichotomy ha with ⟨A,hA,huA,hvA⟩|⟨B,hB,hBn,t,ht,ht1,huB,hvB⟩
  · refine ⟨A,hA,?_⟩
    change R z = z.restrict (p ⁻¹' A)
    have e₁ := restrict_of_full_patch_marginal hp hA huv huA hvA
    have e₂ := restrict_of_full_patch_marginal hp hA (add_comm w r ▸ hwr) (hur.symm.trans huA) (hvw.symm.trans hvA)
    rw [hRu,finite_signed_conversion_congr e₁,finite_signed_conversion_congr e₂]
    dsimp [z]
    rw [VectorMeasure.restrict_sub,VectorMeasure.restrict_toSignedMeasure (hp hA),VectorMeasure.restrict_toSignedMeasure (hp hA)]
  · exfalso
    let D := p ⁻¹' B
    let z' : SignedMeasure S := z.restrict D
    have hzR : R z' = (u.restrict D).toSignedMeasure-(r.restrict D).toSignedMeasure := by
      rw [show R z' = (R z).restrict D from hComm B hB,hRu,VectorMeasure.restrict_sub,
        VectorMeasure.restrict_toSignedMeasure (hp hB),VectorMeasure.restrict_toSignedMeasure (hp hB)]
    have hzQ : z'-R z' = (v.restrict D).toSignedMeasure-(w.restrict D).toSignedMeasure := by
      rw [show R z' = (R z).restrict D from hComm B hB]
      change z.restrict D-(R z).restrict D = _
      rw [← VectorMeasure.restrict_sub,hQv,VectorMeasure.restrict_sub,
        VectorMeasure.restrict_toSignedMeasure (hp hB),VectorMeasure.restrict_toSignedMeasure (hp hB)]
    have hh (a : Measure S) (hA : CountablyGeneratedAC P a) :
        CountablyGeneratedAC P (a.restrict D) := hA.mono Measure.restrict_le_self
    have hu' : CountablyGeneratedAC P (u.restrict D) :=
      hh u ((CountablyGeneratedAC.generator P k).mono Measure.restrict_le_self)
    have hr' : CountablyGeneratedAC P (r.restrict D) :=
      hh r ((CountablyGeneratedAC.generator P l).mono Measure.restrict_le_self)
    have hv' : CountablyGeneratedAC P (v.restrict D) :=
      hh v ((CountablyGeneratedAC.generator P l).mono Measure.restrict_le_self)
    have hw' : CountablyGeneratedAC P (w.restrict D) :=
      hh w ((CountablyGeneratedAC.generator P k).mono Measure.restrict_le_self)
    have h₁m : (u.restrict D).map p=(r.restrict D).map p := by
      rw [← Measure.restrict_map hp hB,← Measure.restrict_map hp hB,hur]
    have h₂m : (v.restrict D).map p=(w.restrict D).map p := by
      rw [← Measure.restrict_map hp hB,← Measure.restrict_map hp hB,hvw]
    have h₁ := liftGauge_fill_same_residual hp hP hFull ht hu' hr' h₁m (by
      rwa [← Measure.restrict_map hp hB])
    have h₂ := liftGauge_fill_same_residual hp hP hFull ht hv' hw' h₂m (by
      rwa [← Measure.restrict_map hp hB])
    have hz' : InScaledDifference (signedLiftSet P) (t : ℝ) z' :=
      affineBinarySwitch_scaledDifference R hR (scaledDifference_signedLiftSet_iff.mpr (hzR ▸ h₁))
        (scaledDifference_signedLiftSet_iff.mpr (hzQ ▸ h₂))
    have hNecessary := liftGauge_cover_necessary hp hP (scaledDifference_signedLiftSet_iff.mp hz')
    have hsD := hs.mono (μ₂ := (P i).restrict D) (ν₂ := (P j).restrict D)
      Measure.restrict_le_self Measure.restrict_le_self
    have hpo : z'.toJordanDecomposition.posPart = (P i).restrict D := by
      dsimp [z',z]
      rw [VectorMeasure.restrict_sub,VectorMeasure.restrict_toSignedMeasure (hp hB),VectorMeasure.restrict_toSignedMeasure (hp hB)]
      exact jordan_pos_of_singular_difference hsD
    rw [hpo,← Measure.restrict_map hp hB,hP] at hNecessary
    have hval := Measure.le_iff'.mp hNecessary B
    rw [Measure.restrict_apply hB,inter_self,Measure.smul_apply,smul_eq_mul] at hval
    have hm := ENNReal.mul_lt_mul_left hBn (measure_ne_top μ B) (ENNReal.coe_lt_coe.mpr ht1)
    exact (not_lt_of_ge hval) (by simpa using hm)

#print axioms affineLiftSwitch_singular_pair
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

include hp in
theorem lift_restrict_mass (hP : ∀ i, (P i).map p = μ) {A : Set X} (hA : MeasurableSet A) (i : Y) :
    ((P i).restrict (p ⁻¹' A)) univ = μ A := by
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,← Measure.map_apply hp hA,hP]

include hp in
theorem affineLiftSwitch_keeps_first_on_cut (hP : ∀ i, (P i).map p = μ)
    (R : SignedMeasure S →ₗ[ℝ] SignedMeasure S) (s : Y → Y → Y)
    (hw : ∀ x y, (P (s x y)).toSignedMeasure = R (P x).toSignedMeasure +
      ((P y).toSignedMeasure-R (P y).toSignedMeasure))
    (i j : Y) (hs : P i ⟂ₘ P j)
    {A : Set X} (hA : MeasurableSet A)
    (hR : R ((P i).toSignedMeasure-(P j).toSignedMeasure) =
      ((P i).toSignedMeasure-(P j).toSignedMeasure).restrict (p ⁻¹' A)) :
    ∀ x y, (P (s x y)).restrict (p ⁻¹' A) = (P x).restrict (p ⁻¹' A) := by
  let D := p ⁻¹' A
  let r : SignedMeasure S →ₗ[ℝ] SignedMeasure S := VectorMeasure.restrictₗ D
  have hra (x : Y) : r (P x).toSignedMeasure = ((P x).restrict D).toSignedMeasure :=
    VectorMeasure.restrict_toSignedMeasure (hp hA)
  have hEq (y : Y) : r (P (s i y)).toSignedMeasure - r (P (s j y)).toSignedMeasure =
      ((P i).restrict D).toSignedMeasure-((P j).restrict D).toSignedMeasure := by
    rw [← map_sub,hw,hw]
    have he : R (P i).toSignedMeasure + ((P y).toSignedMeasure-R (P y).toSignedMeasure) -
        (R (P j).toSignedMeasure + ((P y).toSignedMeasure-R (P y).toSignedMeasure)) =
        R ((P i).toSignedMeasure-(P j).toSignedMeasure) := by rw [map_sub]; abel
    rw [he,hR]
    change (((P i).toSignedMeasure-(P j).toSignedMeasure).restrict D).restrict D = _
    rw [VectorMeasure.restrict_sub,VectorMeasure.restrict_sub,
      VectorMeasure.restrict_restrict,VectorMeasure.restrict_restrict,inter_self,
      VectorMeasure.restrict_toSignedMeasure (hp hA),VectorMeasure.restrict_toSignedMeasure (hp hA)] <;> exact hp hA
  have h₀ (y : Y) : (P (s i y)).restrict D = (P i).restrict D := by
    have e := hEq y
    rw [hra,hra] at e
    have hc := congrArg (fun z : SignedMeasure S => z.toJordanDecomposition.posPart) e
    rw [jordan_pos_of_singular_difference (hs.mono Measure.restrict_le_self Measure.restrict_le_self),
      Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart] at hc
    symm
    apply Measure.eq_of_le_of_measure_univ_eq (hc ▸ Measure.sub_le)
    rw [lift_restrict_mass hp hP hA,lift_restrict_mass hp hP hA]
  have hsxx (x : Y) : P (s x x) = P x := measure_of_toSigned_eq _ _ (by rw [hw]; abel)
  intro x y
  have hd (y : Y) : (P (s x y)).toSignedMeasure-(P (s i y)).toSignedMeasure =
      R (P x).toSignedMeasure-R (P i).toSignedMeasure := by rw [hw,hw]; abel
  have he : (P (s x y)).toSignedMeasure-(P (s i y)).toSignedMeasure =
      (P (s x x)).toSignedMeasure-(P (s i x)).toSignedMeasure := (hd y).trans (hd x).symm
  have hrE := congrArg r he
  rw [map_sub,map_sub,hra,hra,hra,hra] at hrE
  have h_iy := finite_signed_conversion_congr (h₀ y)
  have h_ix := finite_signed_conversion_congr (h₀ x)
  have h_xx := finite_signed_conversion_congr (congrArg (fun η : Measure S => η.restrict D) (hsxx x))
  change ((P (s i y)).restrict D).toSignedMeasure = _ at h_iy
  change ((P (s i x)).restrict D).toSignedMeasure = _ at h_ix
  change ((P (s x x)).restrict D).toSignedMeasure = _ at h_xx
  rw [h_iy,h_ix,h_xx] at hrE
  exact measure_of_toSigned_eq _ _ (sub_left_inj.mp hrE)

include hp in
theorem affineLiftSwitch_is_pasting_of_commutation (hP : ∀ i, (P i).map p = μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (R : SignedMeasure S →ₗ[ℝ] SignedMeasure S) (hR : IsAffineBinarySwitch (signedLiftSet P) R)
    (s : Y → Y → Y)
    (hw : ∀ x y, (P (s x y)).toSignedMeasure = R (P x).toSignedMeasure +
      ((P y).toSignedMeasure-R (P y).toSignedMeasure))
    (i j : Y) (hs : P i ⟂ₘ P j)
    (hComm : ∀ A, MeasurableSet A →
       R (((P i).toSignedMeasure-(P j).toSignedMeasure).restrict (p ⁻¹' A)) =
       (R ((P i).toSignedMeasure-(P j).toSignedMeasure)).restrict (p ⁻¹' A)) :
    ∃ A : Set X, MeasurableSet A ∧
      ∀ x y, P (s x y) = (P x).restrict (p ⁻¹' A)+(P y).restrict (p ⁻¹' A)ᶜ := by
  obtain ⟨A,hA,hcut⟩ := affineLiftSwitch_singular_pair hp hP hFull R hR i j hs hComm
  let Q := LinearMap.id-R
  have hQ (x y : Y) : (P (s y x)).toSignedMeasure = Q (P x).toSignedMeasure +
      ((P y).toSignedMeasure-Q (P y).toSignedMeasure) := by
    rw [hw]
    simp only [Q,LinearMap.sub_apply,LinearMap.id_apply]
    abel
  have hsplit : Q ((P i).toSignedMeasure-(P j).toSignedMeasure) =
      ((P i).toSignedMeasure-(P j).toSignedMeasure).restrict (p ⁻¹' Aᶜ) := by
    change _ = ((P i).toSignedMeasure-(P j).toSignedMeasure).restrict (p ⁻¹' A)ᶜ
    simp only [Q,LinearMap.sub_apply,LinearMap.id_apply]
    rw [hcut,sub_eq_iff_eq_add]
    exact (VectorMeasure.restrict_add_restrict_compl (v := (P i).toSignedMeasure-(P j).toSignedMeasure) (hp hA)).symm.trans (add_comm _ _)
  have hA' := affineLiftSwitch_keeps_first_on_cut hp hP R s hw i j hs hA hcut
  have hB' := affineLiftSwitch_keeps_first_on_cut hp hP Q (fun x y => s y x) hQ i j hs hA.compl hsplit
  refine ⟨A,hA,fun x y => ?_⟩
  calc
    _ = (P (s x y)).restrict (p ⁻¹' A)+(P (s x y)).restrict (p ⁻¹' A)ᶜ :=
      (Measure.restrict_add_restrict_compl (hp hA)).symm
    _ = _ := congrArg₂ (·+·) (hA' x y) (hB' y x)

#print axioms affineLiftSwitch_is_pasting_of_commutation
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {I : Type*} {K : Set V}

theorem hasNoTranslationSymmetry_of_separating_upper_bounds
    (hNE : K.Nonempty) (a : I → V →ₗ[ℝ] ℝ)
    (hBound : ∀ i, ∃ m : ℝ, ∀ x ∈ K, a i x ≤ m)
    (hSep : ∀ z, (∀ i, a i z=0) → z=0) : HasNoTranslationSymmetry K := by
  intro d hd
  have hup (d : V) (hd : ∀ x : V, x∈K ↔ x+d∈K) (i : I) : a i d≤0 := by
    obtain ⟨x,hx⟩ := hNE
    obtain ⟨m,hm⟩ := hBound i
    have hN (n : ℕ) : x+(n : ℝ) • d ∈ K := by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        have h := (hd _).mp ih
        rw [Nat.cast_succ,add_smul,one_smul,← add_assoc]
        exact h
    by_contra! hpos
    obtain ⟨n,hn⟩ := exists_nat_gt ((m-a i x)/(a i d))
    have hlarge := (div_lt_iff₀ hpos).mp hn
    have hsmall := hm _ (hN n)
    rw [map_add,map_smul,smul_eq_mul] at hsmall
    linarith
  have hneg (x : V) : x∈K ↔ x+(-d)∈K :=
    ⟨fun hx => (hd _).mpr (by simpa using hx),fun hx => by simpa using (hd _).mp hx⟩
  exact hSep d (fun i => le_antisymm (hup d hd i) (by simpa using hup (-d) hneg i))

omit [Module ℝ V] in
theorem noTranslationSymmetry_translate (hK : HasNoTranslationSymmetry K) (c : V) :
    HasNoTranslationSymmetry (translatedSet K c) := by
  intro d hd
  apply hK d
  intro x
  have he := hd (x-c)
  change (x-c+c ∈ K ↔ x-c+d+c ∈ K) at he
  have ex : x-c+c=x := sub_add_cancel _ _
  have ed : x-c+d+c=x+d := by abel
  rwa [ex,ed] at he

theorem affineBinarySwitch_translated (R : V →ₗ[ℝ] V)
    (hR : IsAffineBinarySwitch K R) (c : V) :
    IsAffineBinarySwitch (translatedSet K c) R := by
  refine ⟨hR.1,?_⟩
  intro x y hx hy
  have h := hR.2 hx hy
  change R (x+c) + (y+c - R (y+c)) ∈ K at h
  change R x+(y-R y)+c ∈ K
  convert h using 1
  simp only [map_add]
  abel

theorem affineBinarySwitch_commute_on_centered_set (R S : V →ₗ[ℝ] V)
    (hR : IsAffineBinarySwitch K R) (hS : IsAffineBinarySwitch K S)
    (hK : HasNoTranslationSymmetry K) (h0 : 0∈K) {x : V} (hx : x∈K) :
    R (S x)=S (R x) := by
  have e₀ := projectionSwitch_cross_zero R S hK hR.1 (fun ha hb => hR.2 ha hb)
    (fun ha hb => hS.2 ha hb) h0 hx
  let Q := LinearMap.id-R
  have hQQ : ∀ z, Q (Q z)=Q z := by intro w; simp [Q,map_sub,hR.1]
  have hQ : ∀ {x y}, x∈K → y∈K → Q x+(y-Q y)∈K := by
    intro x y hx hy
    rw [add_comm]
    simpa [Q] using hR.2 hy hx
  have e₁ := projectionSwitch_cross_zero Q S hK hQQ hQ (fun ha hb => hS.2 ha hb) h0 hx
  have e₁' : S (R x)-R (S (R x))=0 := by simpa [Q] using e₁
  rw [map_sub,map_sub,sub_eq_zero] at e₀
  exact e₀.trans (sub_eq_zero.mp e₁').symm

theorem affineBinarySwitch_commute_on_differences (R S : V →ₗ[ℝ] V)
    (hR : IsAffineBinarySwitch K R) (hS : IsAffineBinarySwitch K S)
    (hK : HasNoTranslationSymmetry K) {x y : V} (hx : x∈K) (hy : y∈K) :
    R (S (x-y))=S (R (x-y)) := by
  have hx' : x-y ∈ translatedSet K y := by change x-y+y ∈ K; simpa using hx
  have h0 : 0 ∈ translatedSet K y := by change 0+y ∈ K; simpa using hy
  exact affineBinarySwitch_commute_on_centered_set R S (affineBinarySwitch_translated R hR y)
    (affineBinarySwitch_translated S hS y) (noTranslationSymmetry_translate hK y) h0 hx'

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)]
variable {p : Ω → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

include hp in
theorem signedLiftSet_hasNoTranslation [Nonempty Y] (hP : ∀ j, (P j).map p = μ) :
    HasNoTranslationSymmetry (signedLiftSet P) := by
  let a (C : {C : Set Ω // MeasurableSet C}) : SignedMeasure Ω →ₗ[ℝ] ℝ := {
    toFun := fun s => s C
    map_add' := fun _ _ => _root_.add_apply _ _ _
    map_smul' := fun _ _ => _root_.smul_apply _ _ _ }
  have hNE : (signedLiftSet P).Nonempty := ⟨_,⟨Classical.choice inferInstance,rfl⟩⟩
  apply hasNoTranslationSymmetry_of_separating_upper_bounds hNE a
  · intro C
    refine ⟨μ.real univ,?_⟩
    rintro _ ⟨i,rfl⟩
    change (P i).toSignedMeasure C.1 ≤ μ.real univ
    rw [Measure.toSignedMeasure_apply_measurable C.2, measureReal_def,measureReal_def]
    rw [← domination_liftMass P hp μ hP i]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  · intro s hs
    apply VectorMeasure.ext
    intro C hC
    exact (hs ⟨C,hC⟩).trans (_root_.zero_apply _).symm

include hp in
omit [IsFiniteMeasure μ] in
theorem signedLiftSet_baseSwitch (hP : ∀ j, (P j).map p = μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {A : Set X} (hA : MeasurableSet A) :
    IsAffineBinarySwitch (signedLiftSet P)
      (VectorMeasure.restrictₗ (p ⁻¹' A) : SignedMeasure Ω →ₗ[ℝ] SignedMeasure Ω) := by
  constructor
  · intro s
    change (s.restrict (p ⁻¹' A)).restrict (p ⁻¹' A) = s.restrict (p ⁻¹' A)
    rw [VectorMeasure.restrict_restrict s (hp hA) (hp hA),inter_self]
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    let hF := generatedComplete_implies_paste P hp μ hP hFull
    have hA' : @MeasurableSet Ω (measurablePullbackBase hp).sigma (p ⁻¹' A) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
    obtain ⟨k,hk⟩ := hF _ hA' i j
    refine ⟨k,?_⟩
    change (P k).toSignedMeasure = ((P i).toSignedMeasure).restrict (p ⁻¹' A) +
      ((P j).toSignedMeasure-((P j).toSignedMeasure).restrict (p ⁻¹' A))
    rw [Measure.toSignedMeasure_congr hk,Measure.toSignedMeasure_add,
      VectorMeasure.restrict_toSignedMeasure (hp hA),← VectorMeasure.restrict_toSignedMeasure (hp hA).compl]
    have e := VectorMeasure.restrict_add_restrict_compl (v := (P j).toSignedMeasure) (hp hA)
    congr 1
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)

include hp in
/-- Purely from the physical lift space and a binary affine switch,
it is an actual base pasting; cut commutation is a derived identity. -/
theorem affineLiftSwitch_is_pasting (hP : ∀ i, (P i).map p = μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (R : SignedMeasure Ω →ₗ[ℝ] SignedMeasure Ω) (hR : IsAffineBinarySwitch (signedLiftSet P) R)
    (s : Y → Y → Y)
    (hw : ∀ x y, (P (s x y)).toSignedMeasure = R (P x).toSignedMeasure +
      ((P y).toSignedMeasure-R (P y).toSignedMeasure))
    (i j : Y) (hs : P i ⟂ₘ P j) :
    ∃ A : Set X, MeasurableSet A ∧
      ∀ x y, P (s x y) = (P x).restrict (p ⁻¹' A)+(P y).restrict (p ⁻¹' A)ᶜ := by
  haveI : Nonempty Y := ⟨i⟩
  apply affineLiftSwitch_is_pasting_of_commutation hp hP hFull R hR s hw i j hs
  intro A hA
  exact affineBinarySwitch_commute_on_differences R (VectorMeasure.restrictₗ (p ⁻¹' A)) hR
    (signedLiftSet_baseSwitch hp hP hFull hA) (signedLiftSet_hasNoTranslation hp hP)
    (show (P i).toSignedMeasure ∈ signedLiftSet P from ⟨i,rfl⟩)
    (show (P j).toSignedMeasure ∈ signedLiftSet P from ⟨j,rfl⟩)

#print axioms affineLiftSwitch_is_pasting
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function MeasureTheory
universe u v w
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {K : Set V} {ι : Type v} {F : ι → Type w}
variable [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
variable {Kf : ∀ i, Set (F i)}

theorem CenteredAffinePresentation.switch_coordinate_formula
    (A : CenteredAffinePresentation K Kf) {P : ι → V →ₗ[ℝ] V}
    (hP : CenteredProduct K ι P) (hPA : ∀ i, Set.EqOn (P i) (A.coordinate i) K)
    (i : ι) (x y : K) [DecidableEq ι] :
    (A.equiv.symm (Function.update (A.equiv y) i (A.equiv x i))).1 =
      P i x + ((y : V) - P i y) := by
  let z := A.equiv.symm (Function.update (A.equiv y) i (A.equiv x i))
  have hz := A.equiv.apply_symm_apply (Function.update (A.equiv y) i (A.equiv x i))
  apply hP.detect
  intro j
  rw [map_add,map_sub,hPA j z.2,A.coordinate_of_mem j z.2]
  change (A.row j (A.equiv z j)).1 = _
  rw [congrFun hz j]
  by_cases hj : j=i
  · subst j
    rw [Function.update_self,hP.diag,hP.diag,sub_self,add_zero,hPA i x.2,A.coordinate_of_mem i x.2]
  · rw [Function.update_of_ne hj,hP.off hj,hP.off hj,sub_zero,zero_add,
      hPA j y.2,A.coordinate_of_mem j y.2]

/-- Actual switch from an affine product, with no ambient-linear
hypothesis. The idempotent is first constructed on the true difference
span and then extended by zero on any algebraic complement. -/
theorem affineProductSwitch_hasLinearRepresentation (hK : Convex ℝ K)
    (e : K ≃ (∀ i, Kf i)) (he : IsAffineProductOn hK e) (c : K)
    (i : ι) [DecidableEq ι] :
    ∃ R : V →ₗ[ℝ] V, IsAffineBinarySwitch K R ∧
      ∀ x y : K, (e.symm (Function.update (e y) i (e x i))).1 = R x + ((y : V) - R y) := by
  let A := recenteredAffinePresentation hK e he c
  let S := centeredAmbient K c.1
  obtain ⟨P,hPA,hP⟩ := A.induce_linear (centeredSet_span _ _)
  obtain ⟨M,hM⟩ := S.exists_isCompl
  let H := S.projectionOnto M hM
  let R := S.subtype.comp ((P i).comp H)
  have hpH (x : S) : H x.1 = x := Submodule.projectionOnto_apply_left hM x
  have hR (x : V) : R (R x)=R x := by
    change (P i (H ((P i (H x)).1))).1 = _
    rw [hpH,hP.diag]
    rfl
  have hE (x y : K) : (e.symm (Function.update (e y) i (e x i))).1 = R x + (y.1-R y) := by
    let a := centeredEquiv K c.1 x
    let b := centeredEquiv K c.1 y
    let z := e.symm (Function.update (e y) i (e x i))
    have hza : centeredEquiv K c.1 z = A.equiv.symm (Function.update (A.equiv b) i (A.equiv a i)) := by
      apply A.equiv.injective
      rw [A.equiv.apply_symm_apply]
      funext j
      apply Subtype.ext
      have hzj : (A.equiv (centeredEquiv K c.1 z) j).1 = (e z j).1-(e c j).1 := by
        change (recenteredProductEquiv e c (centeredEquiv K c.1 z) j).1 = _
        rw [recenteredProductEquiv_val,Equiv.symm_apply_apply]
      rw [hzj]
      have eh := congrFun (e.apply_symm_apply (Function.update (e y) i (e x i))) j
      change e z j = _ at eh
      rw [eh]
      by_cases hji : j=i
      · subst j
        rw [Function.update_self,Function.update_self]
        change _ = (recenteredProductEquiv e c (centeredEquiv K c.1 x) i).1
        rw [recenteredProductEquiv_val,Equiv.symm_apply_apply]
      · rw [Function.update_of_ne hji,Function.update_of_ne hji]
        change _ = (recenteredProductEquiv e c (centeredEquiv K c.1 y) j).1
        rw [recenteredProductEquiv_val,Equiv.symm_apply_apply]
    have xR : (P i a.1).1 = R x.1 - R c.1 := by
      rw [← map_sub]
      change (P i a.1).1 = (P i (H (x.1-c.1))).1
      have e₀ : x.1-c.1=a.1.1 := rfl
      rw [e₀,hpH]
    have yR : (P i b.1).1 = R y.1 - R c.1 := by
      rw [← map_sub]
      change (P i b.1).1 = (P i (H (y.1-c.1))).1
      have e₀ : y.1-c.1=b.1.1 := rfl
      rw [e₀,hpH]
    have e' := congrArg (fun z : centeredSet K c.1 => z.1.1) hza
    change z.1-c.1 = (A.equiv.symm (Function.update (A.equiv b) i (A.equiv a i))).1.1 at e'
    rw [A.switch_coordinate_formula hP hPA i a b] at e'
    change z.1-c.1 = (P i a.1).1 + (y.1-c.1 - (P i b.1).1) at e'
    rw [xR,yR] at e'
    change z.1 = _
    calc
      z.1 = (z.1-c.1)+c.1 := (sub_add_cancel _ _).symm
      _ = _ := by rw [e']; abel
  refine ⟨R,⟨hR,?_⟩,hE⟩
  intro x y hx hy
  rw [← hE (⟨x,hx⟩ : K) (⟨y,hy⟩ : K)]
  exact (e.symm (Function.update (e ⟨y,hy⟩) i (e ⟨x,hx⟩ i))).2

#print axioms affineProductSwitch_hasLinearRepresentation
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Function InvariantsAndUniversality.StatisticalExperiments
open scoped NNReal ENNReal
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)]
variable {p : Ω → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

include hp in
omit [IsFiniteMeasure μ] in
theorem signedLiftSet_convex (hP : ∀ j, (P j).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) : Convex ℝ (signedLiftSet P) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ a b ha hb hab
  let u := a.toNNReal • P i + b.toNNReal • P j
  have hgen : CountablyGeneratedAC P u :=
    ((CountablyGeneratedAC.generator P i).smul _).add ((CountablyGeneratedAC.generator P j).smul _)
  have hm : u.map p = μ := by
    change (a.toNNReal • P i + b.toNNReal • P j).map p = _
    rw [Measure.map_add _ _ hp,Measure.map_smul _ hp.aemeasurable,
      Measure.map_smul _ hp.aemeasurable,hP,hP,← add_smul,← Real.toNNReal_add ha hb,hab,Real.toNNReal_one,one_smul]
  obtain ⟨k,hk⟩ := hFull u hgen hm
  refine ⟨k,?_⟩
  change (P k).toSignedMeasure = _
  rw [Measure.toSignedMeasure_congr hk]
  change (a.toNNReal • P i + b.toNNReal • P j).toSignedMeasure = _
  rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_smul,Measure.toSignedMeasure_smul]
  simp only [NNReal.smul_def,Real.coe_toNNReal a ha,Real.coe_toNNReal b hb]

universe v w
variable {ι : Type v} {F : ι → Type w}
variable [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
variable {Kf : ∀ i, Set (F i)}

include hp in
/-- The genuine affine product switch of the printed recognition proof
is a physical base pasting, with rank-two supplied by the book's
branching hypothesis. -/
theorem affineProductSwitch_is_physical_pasting [Nonempty Y] (hP : ∀ j, (P j).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hRank : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n))
    (h₂ : μ (R 2)ᶜ=0)
    (e : signedLiftSet P ≃ (∀ i, Kf i)) (he : IsAffineProductOn (signedLiftSet_convex hp hP hFull) e)
    (i : ι) [DecidableEq ι] :
    ∃ A : Set X, MeasurableSet A ∧
      ∀ x y : Y, (e.symm (Function.update (e ⟨(P y).toSignedMeasure,⟨y,rfl⟩⟩) i
                (e ⟨(P x).toSignedMeasure,⟨x,rfl⟩⟩ i))).1 =
        ((P x).restrict (p ⁻¹' A)+(P y).restrict (p ⁻¹' A)ᶜ).toSignedMeasure := by
  let y₀ : Y := Classical.choice inferInstance
  let c : signedLiftSet P := ⟨(P y₀).toSignedMeasure,⟨y₀,rfl⟩⟩
  obtain ⟨Q,hQ,hq⟩ := affineProductSwitch_hasLinearRepresentation _ e he c i
  have K0 : ∀ x y : Y, ∃ z : Y, (P z).toSignedMeasure =
      Q (P x).toSignedMeasure + ((P y).toSignedMeasure-Q (P y).toSignedMeasure) :=
    fun x y => hQ.2 (show (P x).toSignedMeasure ∈ signedLiftSet P from ⟨x,rfl⟩)
      (show (P y).toSignedMeasure ∈ signedLiftSet P from ⟨y,rfl⟩)
  choose s hs using K0
  have hS := singularRowsOnCuts_of_rank_two hp hFull hP hRank h₂
  obtain ⟨j,k,hjk⟩ := hS univ MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hjk
  obtain ⟨A,hA,h⟩ := affineLiftSwitch_is_pasting hp hP hFull Q hQ s hs j k hjk
  refine ⟨A,hA,fun x y => ?_⟩
  exact (hq _ _).trans ((hs x y).symm.trans (Measure.toSignedMeasure_congr (h x y)))

#print axioms affineProductSwitch_is_physical_pasting
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Ω : Type*} [MeasurableSpace Ω]

@[expose] def allFinitePositive (Ω : Type*) [MeasurableSpace Ω]
    (a : {a : Measure Ω // IsFiniteMeasure a}) : Measure Ω := a.1

instance allFinitePositive_isFiniteMeasure (a : {a : Measure Ω // IsFiniteMeasure a}) :
    IsFiniteMeasure (allFinitePositive Ω a) := a.2

theorem allFinitePositive_generated (a : Measure Ω) [IsFiniteMeasure a] :
    CountablyGeneratedAC (allFinitePositive Ω) a :=
  CountablyGeneratedAC.generator (allFinitePositive Ω) ⟨a,inferInstance⟩

@[expose] def allFiniteSignedLift (Ω : Type*) [MeasurableSpace Ω] :
    SignedMeasure Ω →ₗ[ℝ] signedGeneratedBand (allFinitePositive Ω) where
  toFun s := ⟨s,allFinitePositive_generated s.totalVariation⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable {I : Type*} (G : I → Measure Ω) [∀ i, IsFiniteMeasure (G i)]

@[expose] def finiteBandPartArrow :
    PositiveBandArrow (allFinitePositive Ω) (allFinitePositive Ω) where
  map := finiteBandPart G
  finite u _ _ := isFiniteMeasure_of_le u (finiteBandPart_le _ _)
  mem u _ _ := allFinitePositive_generated (finiteBandPart G u)
  add := finiteBandPart_add G
  smul c u _ := finiteBandPart_smul_nnreal G u c

@[expose] def finiteSignedBandProjection : SignedMeasure Ω →ₗ[ℝ] SignedMeasure Ω :=
  (signedGeneratedBand (allFinitePositive Ω)).subtype.comp
    ((finiteBandPartArrow G).toSignedLinear.comp (allFiniteSignedLift Ω))

theorem finiteSignedBandProjection_positive (a : Measure Ω) [IsFiniteMeasure a] :
    finiteSignedBandProjection G a.toSignedMeasure = (finiteBandPart G a).toSignedMeasure :=
  (finiteBandPartArrow G).signedVal_positive _ (allFinitePositive_generated a)

theorem finiteSignedBandProjection_idem (z : SignedMeasure Ω) :
    finiteSignedBandProjection G (finiteSignedBandProjection G z) = finiteSignedBandProjection G z := by
  let D := (finiteBandPartArrow G).toSignedLinear
  have h : D.comp D = D := by
    apply bandLinear_ext_on_positive
    intro u hu _
    apply Subtype.ext
    change (D (D ⟨u.toSignedMeasure,_⟩)).1 = (D ⟨u.toSignedMeasure,_⟩).1
    have e : D ⟨u.toSignedMeasure, signed_toSignedMeasure_mem _ _ (allFinitePositive_generated u)⟩ =
        ⟨(finiteBandPart G u).toSignedMeasure,
          signed_toSignedMeasure_mem _ _ (allFinitePositive_generated (finiteBandPart G u))⟩ :=
      Subtype.ext (finiteSignedBandProjection_positive G u)
    rw [e]
    have hD := (finiteBandPartArrow G).signedVal_positive (finiteBandPart G u)
      (allFinitePositive_generated (finiteBandPart G u))
    letI : IsFiniteMeasure ((finiteBandPartArrow G).map (finiteBandPart G u)) :=
      (finiteBandPartArrow G).finite _ (allFinitePositive_generated (finiteBandPart G u))
    exact hD.trans (finite_signed_conversion_congr (finiteBandPart_idempotent G u))
  exact congrArg Subtype.val (DFunLike.congr_fun h (allFiniteSignedLift Ω z))

variable {A B : Type*}

/-- In a physical metric rectangle product, the abstract first-factor
switch is the positive band projection switch on actual signed measures. -/
theorem metricProduct_switchLinear (Q : A → B → Measure Ω) [∀ a b, IsFiniteMeasure (Q a b)]
    (hRect : EveryRectangleMetric Q) :
    ∃ R : SignedMeasure Ω →ₗ[ℝ] SignedMeasure Ω,
      (∀ z, R (R z)=R z) ∧
      ∀ a a' b b', (Q a b').toSignedMeasure = R (Q a b).toSignedMeasure +
        ((Q a' b').toSignedMeasure-R (Q a' b').toSignedMeasure) := by
  let R := finiteSignedBandProjection (leftChanges Q)
  letI : ∀ x y, IsFiniteMeasure (finiteBandRest (leftChanges Q) (Q x y)) :=
    fun x y => isFiniteMeasure_of_le (Q x y) (finiteBandRest_le _ _)
  obtain ⟨hL,hC,_,_,_⟩ := rectangle_unmarked_band_separation Q hRect
  refine ⟨R,finiteSignedBandProjection_idem _,?_⟩
  intro a a' b b'
  have hq (x : A) (y : B) : (Q x y).toSignedMeasure = R (Q x y).toSignedMeasure +
     (finiteBandRest (leftChanges Q) (Q x y)).toSignedMeasure := by
    rw [finiteSignedBandProjection_positive,← Measure.toSignedMeasure_add]
    exact finite_signed_conversion_congr ((finiteBandPart_add_rest _ _).symm)
  have ha : R (Q a b).toSignedMeasure = R (Q a b').toSignedMeasure := by
    simp only [finiteSignedBandProjection_positive,R]
    exact finite_signed_conversion_congr (hL a b b')
  have hC' := finite_signed_conversion_congr (hC a a' b')
  have hr : (Q a' b').toSignedMeasure-R (Q a' b').toSignedMeasure =
      (finiteBandRest (leftChanges Q) (Q a b')).toSignedMeasure := by
    have e := hq a' b'
    nth_rw 1 [e]
    rw [← hC']
    abel
  rw [ha,hr]
  exact hq a b'

theorem everyRectangleMetric_of_sum (Q : A → B → Measure Ω) (d₁ : A → A → ℝ) (d₂ : B → B → ℝ)
    (hd₁ : ∀ x, d₁ x x=0) (hd₂ : ∀ x, d₂ x x=0)
    (h : ∀ x x' y y', overlapDistance (Q x y) (Q x' y') = d₁ x x'+d₂ y y') :
    EveryRectangleMetric Q := by
  intro x x' y y'
  simp only [h,hd₁,hd₂,add_zero,zero_add]
  exact ⟨True.intro,add_comm _ _,True.intro,add_comm _ _⟩

variable {X Y : Type*} [MeasurableSpace X]
variable {P : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)]
variable {p : Ω → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

include hp in
/-- The metric alternative in exact recognition of the base: there is
no affine hypothesis on the coordinates of the product. -/
theorem metricProductSwitch_is_physical_pasting [Nonempty Y] (hP : ∀ j, (P j).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hRank : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n))
    (h₂ : μ (R 2)ᶜ=0) (e : Y ≃ A×B)
    (hRect : EveryRectangleMetric (fun a b => P (e.symm (a,b)))) :
    ∃ C : Set X, MeasurableSet C ∧
      ∀ x y : Y, P (e.symm ((e x).1,(e y).2)) =
        (P x).restrict (p ⁻¹' C)+(P y).restrict (p ⁻¹' C)ᶜ := by
  let Q (a : A) (b : B) := P (e.symm (a,b))
  let s (x y : Y) := e.symm ((e x).1,(e y).2)
  obtain ⟨T,hT,he⟩ := metricProduct_switchLinear Q hRect
  have hw (x y : Y) : (P (s x y)).toSignedMeasure =
      T (P x).toSignedMeasure + ((P y).toSignedMeasure-T (P y).toSignedMeasure) := by
    have h := he (e x).1 (e y).1 (e x).2 (e y).2
    change (P (s x y)).toSignedMeasure = T (P (e.symm (e x))).toSignedMeasure +
      ((P (e.symm (e y))).toSignedMeasure-T (P (e.symm (e y))).toSignedMeasure) at h
    simpa using h
  have hT' : IsAffineBinarySwitch (signedLiftSet P) T := by
    refine ⟨hT,?_⟩
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨s x y,hw x y⟩
  obtain ⟨j,k,hjk⟩ := singularRowsOnCuts_of_rank_two hp hFull hP hRank h₂ univ MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hjk
  exact affineLiftSwitch_is_pasting hp hP hFull T hT' s hw j k hjk

#print axioms metricProductSwitch_is_physical_pasting
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
universe us uo ux uz uy
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Z : Type uz} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
variable (P : Y → Measure S) (T : Y → Measure Ω) [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (T i)]

@[expose] def signedPhysicalRow (i : Y) : signedGeneratedBand P :=
  ⟨(P i).toSignedMeasure,signed_toSignedMeasure_mem P _ (CountablyGeneratedAC.generator P i)⟩

theorem SignedMassLeftInverse.row_subtype {F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P}
    (h : SignedMassLeftInverse P T F) (i : Y) :
    F (signedPhysicalRow T i) = signedPhysicalRow P i := Subtype.ext (h.row i)

theorem SignedMassLeftInverse.comp_self {F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P}
    {G : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T}
    (hF : SignedMassLeftInverse P T F) (hG : SignedMassLeftInverse T P G) :
    SignedMassLeftInverse P P (F.comp G) := by
  refine ⟨fun x hx => hF.positive _ (hG.positive _ hx),fun x => (hF.mass _).trans (hG.mass _),?_⟩
  intro i
  change (F (G (signedPhysicalRow P i))).1 = _
  rw [hG.row_subtype T P i,hF.row_subtype P T i]
  rfl

theorem signedMassLeftInverse_identity :
    SignedMassLeftInverse P P (LinearMap.id : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand P) :=
  ⟨fun _ h => h,fun _ => rfl,fun _ => rfl⟩

theorem signedMassLeftInverse_totalVariation_le
    {F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P} (hF : SignedMassLeftInverse P T F)
    (s : signedGeneratedBand T) : (F s).1.totalVariation univ ≤ s.1.totalVariation univ := by
  rw [← signedBandArrow_toSignedLinear F hF.positive]
  exact (signedBandArrow F hF.positive).signedVal_totalVariation_le
    (fun ν _ hν => (signedMassLeftInverse_arrow_mass F hF ν hν).le) s

variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

include hp hq in
/-- The actual two-way lattice/variation reconstruction obtained from
the separately checked unmarked decoder, without imposing a spatial
identification of the two bases. -/
theorem metricLift_signed_lattice_reconstruction [Nonempty Y]
    (hP : ∀ i, (P i).map p=μ) (hQ : ∀ i, (T i).map q=ν)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n)) (hR₂ : μ (R 2)ᶜ=0)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (hMass : ∀ y, T y univ=P y univ)
    (hIso : ∀ y z, overlapDistance (T y) (T z)=overlapDistance (P y) (P z)) :
    ∃ E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T,
      SignedMassLeftInverse T P E.toLinearMap ∧ SignedMassLeftInverse P T E.symm.toLinearMap ∧
      (∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) ∧
      (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) ∧
      (∀ F : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T,
        SignedMassLeftInverse T P F → F=E.toLinearMap) := by
  obtain ⟨D,_,_,_,_,_,hD,hDu,_,_⟩ := metricDecodingUnmarked.{us,uo,ux,uy,0,0}
    P T hp μ hP hFull hR hR₂ hMass hIso
  obtain ⟨C,_,_,_,_,_,hC,hCu,_,_⟩ := metricDecodingUnmarked.{uo,us,uz,uy,0,0}
    T P hq ν hQ hFull' hR' hR'₂ (fun y => (hMass y).symm) (fun y z => (hIso y z).symm)
  obtain ⟨I,_,_,_,_,_,_,hIu,_,_⟩ := metricDecodingUnmarked.{us,us,ux,uy,0,0}
    P P hp μ hP hFull hR hR₂ (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨J,_,_,_,_,_,_,hJu,_,_⟩ := metricDecodingUnmarked.{uo,uo,uz,uy,0,0}
    T T hq ν hQ hFull' hR' hR'₂ (fun _ => rfl) (fun _ _ => rfl)
  let F := C.toSignedLinear
  let G := D.toSignedLinear
  have hGF : G.comp F = LinearMap.id := (hIu _ (hD.comp_self P T hC)).trans
    (hIu _ (signedMassLeftInverse_identity P)).symm
  have hFG : F.comp G = LinearMap.id := (hJu _ (hC.comp_self T P hD)).trans
    (hJu _ (signedMassLeftInverse_identity T)).symm
  let E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T := {
    toLinearMap := F
    invFun := G
    left_inv := DFunLike.congr_fun hGF
    right_inv := DFunLike.congr_fun hFG }
  refine ⟨E,hC,hD,?_,?_,fun L hL => (hCu L hL).trans rfl⟩
  · intro z
    have h₁ := signedMassLeftInverse_totalVariation_le T P hC z
    have h₂ := signedMassLeftInverse_totalVariation_le P T hD (E z)
    change (E.symm (E z)).1.totalVariation univ ≤ (E z).1.totalVariation univ at h₂
    rw [E.symm_apply_apply] at h₂
    exact le_antisymm h₁ h₂
  · intro z w
    constructor
    · intro h
      have h' : 0 ≤ (E w-E z).1 := sub_nonneg.mpr h
      have e' := hD.positive _ h'
      change 0 ≤ (E.symm (E w-E z)).1 at e'
      have ee : E.symm (E w-E z) = w-z := by
        calc
          _ = E.symm (E w) - E.symm (E z) := map_sub E.symm.toLinearMap _ _
          _ = _ := by rw [E.symm_apply_apply,E.symm_apply_apply]
      rw [ee] at e'
      exact sub_nonneg.mp e'
    · intro h
      have h' : 0 ≤ (w-z).1 := sub_nonneg.mpr h
      have e' := hC.positive _ h'
      change 0 ≤ (E (w-z)).1 at e'
      have ee : E (w-z) = E w-E z := map_sub E.toLinearMap _ _
      rw [ee] at e'
      exact sub_nonneg.mp e'

#print axioms metricLift_signed_lattice_reconstruction
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

@[expose] def physicalPaste (P : Y → Measure S) (p : S → X) (A : Set X) (x y : Y) :=
  (P x).restrict (p ⁻¹' A) + (P y).restrict (p ⁻¹' A)ᶜ

def PhysicalCutMatch (P : Y → Measure S) (T : Y → Measure Ω) (p : S → X) (q : Ω → Z)
    (A : Set X) (B : Set Z) : Prop :=
  ∀ x y z : Y, P z=physicalPaste P p A x y ↔ T z=physicalPaste T q B x y

include hp in
theorem physicalPaste_split {A : Set X} (hA : MeasurableSet A) (x y : Y) :
    (physicalPaste P p A x y).restrict (p ⁻¹' A) = (P x).restrict (p ⁻¹' A) ∧
    (physicalPaste P p A x y).restrict (p ⁻¹' A)ᶜ = (P y).restrict (p ⁻¹' A)ᶜ := by
  have h := hp hA
  constructor <;> simp [physicalPaste,Measure.restrict_add,Measure.restrict_restrict,h,h.compl]

include hp in
theorem physicalPaste_distance {A : Set X} (hA : MeasurableSet A) (x y x' y' : Y) :
    overlapDistance (physicalPaste P p A x y) (physicalPaste P p A x' y') =
      overlapDistance ((P x).restrict (p ⁻¹' A)) ((P x').restrict (p ⁻¹' A)) +
        overlapDistance ((P y).restrict (p ⁻¹' A)ᶜ) ((P y').restrict (p ⁻¹' A)ᶜ) := by
  let u := physicalPaste P p A x y
  let v := physicalPaste P p A x' y'
  haveI : IsFiniteMeasure u := by dsimp [u,physicalPaste]; infer_instance
  haveI : IsFiniteMeasure v := by dsimp [v,physicalPaste]; infer_instance
  have h := hp hA
  have eu := physicalPaste_split (P := P) hp hA x y
  have ev := physicalPaste_split (P := P) hp hA x' y'
  have hg : u-v = ((P x).restrict (p ⁻¹' A) - (P x').restrict (p ⁻¹' A)) +
      ((P y).restrict (p ⁻¹' A)ᶜ - (P y').restrict (p ⁻¹' A)ᶜ) := by
    calc
      _ = (u-v).restrict (p ⁻¹' A) + (u-v).restrict (p ⁻¹' A)ᶜ :=
        (Measure.restrict_add_restrict_compl h).symm
      _ = _ := by
        rw [Measure.restrict_sub_eq_restrict_sub_restrict h,
          Measure.restrict_sub_eq_restrict_sub_restrict h.compl]
        dsimp only [u,v]
        rw [eu.1,eu.2,ev.1,ev.2]
  change overlapDistance u v = _
  rw [overlapDistance_eq_sub_mass,overlapDistance_eq_sub_mass,overlapDistance_eq_sub_mass,hg,
    Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

theorem overlapDistance_eq_zero_implies_bilateral {a b : Measure S} [IsFiniteMeasure a] [IsFiniteMeasure b]
    (h₁ : overlapDistance a b=0) (h₂ : overlapDistance b a=0) : a=b := by
  rw [overlapDistance_eq_sub_mass] at h₁ h₂
  have e₁ : (a-b) univ=0 :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp (by simpa using h₁)
  have e₂ : (b-a) univ=0 :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp (by simpa using h₂)
  apply le_antisymm
  · simpa using (Measure.sub_le_iff_le_add (ξ := 0)).mp (Measure.measure_univ_eq_zero.mp e₁).le
  · simpa using (Measure.sub_le_iff_le_add (ξ := 0)).mp (Measure.measure_univ_eq_zero.mp e₂).le

theorem metricLaws_congr (hIso : ∀ y z, overlapDistance (T y) (T z)=overlapDistance (P y) (P z))
    {x y : Y} (he : P x=P y) : T x=T y := by
  apply overlapDistance_eq_zero_implies_bilateral
  · rw [hIso,he]; simp [overlapDistance]
  · rw [hIso,he]; simp [overlapDistance]

include hp in
theorem physicalPaste_exists (hP : ∀ j, (P j).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {A : Set X} (hA : MeasurableSet A) (x y : Y) :
    ∃ z, P z=physicalPaste P p A x y :=
  generatedComplete_implies_paste P hp μ hP hFull _ (MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩) x y

include hp hq in
/-- Conjugating a base switch under an unmarked metric bijection gives
an actual measurable target cut. Only events modulo their own bases
will be identified, never a spatial choice of base points. -/
theorem metricLift_exists_physicalCutMatch [Nonempty Y]
    (hP : ∀ i, (P i).map p=μ) (hQ : ∀ i, (T i).map q=ν)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (hI : ∀ y z, overlapDistance (T y) (T z)=overlapDistance (P y) (P z))
    {A : Set X} (hA : MeasurableSet A) :
    ∃ B : Set Z, MeasurableSet B ∧ PhysicalCutMatch P T p q A B := by
  have hE (x y : Y) := physicalPaste_exists hp hP hFull hA x y
  choose s hs using hE
  let Q (x y : Y) := T (s x y)
  have hRect : EveryRectangleMetric Q := by
    apply everyRectangleMetric_of_sum Q
      (fun x x' => overlapDistance ((P x).restrict (p ⁻¹' A)) ((P x').restrict (p ⁻¹' A)))
      (fun y y' => overlapDistance ((P y).restrict (p ⁻¹' A)ᶜ) ((P y').restrict (p ⁻¹' A)ᶜ))
    · intro; simp [overlapDistance]
    · intro; simp [overlapDistance]
    · intro x x' y y'
      change overlapDistance (T (s x y)) (T (s x' y')) = _
      rw [hI,hs,hs]
      exact physicalPaste_distance hp hA x y x' y'
  obtain ⟨D,hD,hDR⟩ := metricProduct_switchLinear Q hRect
  have hs0 (x : Y) : T (s x x)=T x :=
    metricLaws_congr hI ((hs x x).trans (Measure.restrict_add_restrict_compl (hp hA)))
  have hE (x y : Y) : (T (s x y)).toSignedMeasure =
      D (T x).toSignedMeasure + ((T y).toSignedMeasure-D (T y).toSignedMeasure) := by
    have h := hDR x y x y
    change (T (s x y)).toSignedMeasure = D (T (s x x)).toSignedMeasure +
      ((T (s y y)).toSignedMeasure-D (T (s y y)).toSignedMeasure) at h
    rw [finite_signed_conversion_congr (hs0 x),finite_signed_conversion_congr (hs0 y)] at h
    exact h
  have hDS : IsAffineBinarySwitch (signedLiftSet T) D := by
    refine ⟨hD,?_⟩
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨s x y,hE x y⟩
  obtain ⟨j,k,hjk⟩ := singularRowsOnCuts_of_rank_two hq hFull' hQ hR' hR'₂ univ MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hjk
  obtain ⟨B,hB,h⟩ := affineLiftSwitch_is_pasting hq hQ hFull' D hDS s hE j k hjk
  refine ⟨B,hB,?_⟩
  intro x y z
  exact ⟨fun he => (metricLaws_congr hI (he.trans (hs x y).symm)).trans (h x y),
    fun he => (metricLaws_congr (fun x y => (hI x y).symm) (he.trans (h x y).symm)).trans (hs x y)⟩

#print axioms metricLift_exists_physicalCutMatch
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y → Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

include hp in
theorem physicalPaste_congr_base (hP : ∀ y, (P y).map p=μ)
    {A B : Set X} (h : A =ᵐ[μ] B) (x y : Y) :
    physicalPaste P p A x y = physicalPaste P p B x y := by
  have hx : A =ᵐ[(P x).map p] B := by rwa [hP]
  have hy : A =ᵐ[(P y).map p] B := by rwa [hP]
  have hx' : p ⁻¹' A =ᵐ[P x] p ⁻¹' B := ae_of_ae_map hp.aemeasurable hx
  have hy' : p ⁻¹' A =ᵐ[P y] p ⁻¹' B := ae_of_ae_map hp.aemeasurable hy
  exact congrArg₂ (·+·) (Measure.restrict_congr_set hx') (Measure.restrict_congr_set hy'.compl)

include hp in
theorem physicalPaste_detect_base (hP : ∀ y, (P y).map p=μ) {j k : Y} (hs : P j ⟂ₘ P k)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : physicalPaste P p A j k = physicalPaste P p B j k) :
    EventMeasureAlgebra.ofSet μ hA = EventMeasureAlgebra.ofSet μ hB := by
  obtain ⟨C,hC,hkC,hjCc⟩ := hs.symm
  have hE (D : Set X) : (physicalPaste P p D j k).restrict C = (P j).restrict (p ⁻¹' D) := by
    have e₁ : ((P j).restrict (p ⁻¹' D)) Cᶜ = 0 := by
      have hh : ((P j).restrict (p ⁻¹' D)) Cᶜ ≤ (P j) Cᶜ := Measure.restrict_le_self _
      rw [hjCc] at hh
      exact le_antisymm hh zero_le
    have e₂ : ((P k).restrict (p ⁻¹' D)ᶜ) C = 0 := by
      have hh : ((P k).restrict (p ⁻¹' D)ᶜ) C ≤ (P k) C := Measure.restrict_le_self _
      rw [hkC] at hh
      exact le_antisymm hh zero_le
    rw [physicalPaste,Measure.restrict_add,restrict_of_zero_compl_finite _ hC e₁,
      Measure.restrict_eq_zero.mpr e₂,add_zero]
  have he := congrArg (fun u : Measure S => u.restrict C) h
  rw [hE,hE] at he
  have he' := congrArg (Measure.map p) he
  rw [← Measure.restrict_map hp hA,← Measure.restrict_map hp hB,hP] at he'
  exact Subtype.ext he'

include hp in
theorem physicalPaste_nested
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {x y w : Y} (hw : P w = physicalPaste P p B x y) :
    physicalPaste P p A w y = physicalPaste P p (A∩B) x y := by
  let D := p ⁻¹' A
  let E := p ⁻¹' B
  have hD : MeasurableSet D := hp hA
  have hE : MeasurableSet E := hp hB
  dsimp only [physicalPaste] at hw
  change (P w).restrict D+(P y).restrict Dᶜ =
    (P x).restrict (D∩E)+(P y).restrict (D∩E)ᶜ
  rw [hw,Measure.restrict_add,Measure.restrict_restrict hD,Measure.restrict_restrict hD,add_assoc]
  congr 1
  rw [← Measure.restrict_union (μ := P y)]
  · congr 1
    ext a
    simp only [mem_compl_iff,mem_inter_iff,mem_union]
    tauto
  · exact Set.disjoint_left.mpr fun a ha hb => hb ha.1
  · exact hD.compl

include hp in
theorem physicalPaste_singular_mass (hP : ∀ y, (P y).map p=μ)
    {i j : Y} (hs : P i ⟂ₘ P j) {A : Set X} (hA : MeasurableSet A) :
    overlapDistance (physicalPaste P p A i j) (P j) = (μ A).toReal := by
  have e : physicalPaste P p A j j = P j := Measure.restrict_add_restrict_compl (hp hA)
  rw [← e,physicalPaste_distance hp hA]
  have e₀ : overlapDistance ((P j).restrict (p ⁻¹' A)ᶜ) ((P j).restrict (p ⁻¹' A)ᶜ) = 0 := by
    simp [overlapDistance]
  rw [e₀,add_zero,overlapDistance_eq_sub_mass]
  let u := (P i).restrict (p ⁻¹' A)
  let v := (P j).restrict (p ⁻¹' A)
  have e₁ : (u.toSignedMeasure-v.toSignedMeasure).toJordanDecomposition.posPart=u :=
    jordan_pos_of_singular_difference (hs.mono Measure.restrict_le_self Measure.restrict_le_self)
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart] at e₁
  change ((u-v) univ).toReal = _
  rw [e₁,lift_restrict_mass hp hP hA]

#print axioms physicalPaste_detect_base
#print axioms physicalPaste_singular_mass
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable (hP : ∀ y, (P y).map p=μ) (hQ : ∀ y, (T y).map q=ν)

def EventCutMatch (P : Y → Measure S) (T : Y → Measure Ω) (p : S → X) (q : Ω → Z)
    (a : EventMeasureAlgebra μ) (b : EventMeasureAlgebra ν) : Prop :=
  PhysicalCutMatch P T p q a.rep b.rep

include hp hq hP hQ in
theorem eventCutMatch_ofSet {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    EventCutMatch P T p q (EventMeasureAlgebra.ofSet μ hA) (EventMeasureAlgebra.ofSet ν hB) ↔
      PhysicalCutMatch P T p q A B := by
  let a := EventMeasureAlgebra.ofSet μ hA
  let b := EventMeasureAlgebra.ofSet ν hB
  have ea : EventMeasureAlgebra.ofSet μ a.rep_measurable = a := Subtype.ext a.rep_restrict.symm
  have eb : EventMeasureAlgebra.ofSet ν b.rep_measurable = b := Subtype.ext b.rep_restrict.symm
  have hA' := (EventMeasureAlgebra.ofSet_eq_iff μ a.rep_measurable hA).mp ea
  have hB' := (EventMeasureAlgebra.ofSet_eq_iff ν b.rep_measurable hB).mp eb
  change (∀ x y z, P z=physicalPaste P p a.rep x y ↔ T z=physicalPaste T q b.rep x y) ↔ _
  simp only [physicalPaste_congr_base hp hP hA',physicalPaste_congr_base hq hQ hB']
  rfl

include hp hq hP in
theorem physicalCutMatch_intersection (hFull : GeneratedCompleteLiftFamily P p μ)
    {A A' : Set X} {B B' : Set Z} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (h : PhysicalCutMatch P T p q A B) (h' : PhysicalCutMatch P T p q A' B') :
    PhysicalCutMatch P T p q (A∩A') (B∩B') := by
  intro x y z
  obtain ⟨w,hw⟩ := physicalPaste_exists hp hP hFull hA' x y
  have hw' := (h' x y w).mp hw
  rw [← physicalPaste_nested hp hA hA' hw,← physicalPaste_nested hq hB hB' hw']
  exact h w y z

include hp hq hP hQ in
theorem eventCutMatch_inf (hFull : GeneratedCompleteLiftFamily P p μ)
    {a a' : EventMeasureAlgebra μ} {b b' : EventMeasureAlgebra ν}
    (h : EventCutMatch P T p q a b) (h' : EventCutMatch P T p q a' b') :
    EventCutMatch P T p q (a⊓a') (b⊓b') := by
  have ea : EventMeasureAlgebra.ofSet μ a.rep_measurable = a := Subtype.ext a.rep_restrict.symm
  have ea' : EventMeasureAlgebra.ofSet μ a'.rep_measurable = a' := Subtype.ext a'.rep_restrict.symm
  have eb : EventMeasureAlgebra.ofSet ν b.rep_measurable = b := Subtype.ext b.rep_restrict.symm
  have eb' : EventMeasureAlgebra.ofSet ν b'.rep_measurable = b' := Subtype.ext b'.rep_restrict.symm
  rw [← ea,← ea',← eb,← eb',EventMeasureAlgebra.ofSet_inf,EventMeasureAlgebra.ofSet_inf]
  exact (eventCutMatch_ofSet hp hq hP hQ _ _).mpr
    (physicalCutMatch_intersection hp hq hP hFull a.rep_measurable a'.rep_measurable
      b.rep_measurable b'.rep_measurable h h')

include hp hq hP hQ in
theorem eventCutMatch_unique_right (hFull : GeneratedCompleteLiftFamily P p μ)
    {i j : Y} (hs : T i ⟂ₘ T j)
    {a : EventMeasureAlgebra μ} {b b' : EventMeasureAlgebra ν}
    (h : EventCutMatch P T p q a b) (h' : EventCutMatch P T p q a b') : b=b' := by
  obtain ⟨w,hw⟩ := physicalPaste_exists hp hP hFull a.rep_measurable i j
  have he := ((h i j w).mp hw).symm.trans ((h' i j w).mp hw)
  have e := physicalPaste_detect_base hq hQ hs b.rep_measurable b'.rep_measurable he
  exact (Subtype.ext b.rep_restrict).trans (e.trans (Subtype.ext b'.rep_restrict.symm))

theorem eventCutMatch_symm {a : EventMeasureAlgebra μ} {b : EventMeasureAlgebra ν}
    (h : EventCutMatch P T p q a b) : EventCutMatch T P q p b a :=
  fun i j k => (h i j k).symm

include hp hq hP hQ in
theorem baseCut_orderIso (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {i j k l : Y} (hS : P i ⟂ₘ P j) (hT : T k ⟂ₘ T l)
    (hF : ∀ a : EventMeasureAlgebra μ, ∃ b : EventMeasureAlgebra ν, EventCutMatch P T p q a b)
    (hG : ∀ b : EventMeasureAlgebra ν, ∃ a : EventMeasureAlgebra μ, EventCutMatch P T p q a b) :
    ∃! φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
      ∀ a, EventCutMatch P T p q a (φ a) := by
  let F (a : EventMeasureAlgebra μ) := Classical.choose (hF a)
  have hf (a) : EventCutMatch P T p q a (F a) := Classical.choose_spec (hF a)
  have hInject : Injective F := by
    intro a a' ha
    have h₁ : EventCutMatch T P q p (F a') a := eventCutMatch_symm (ha ▸ hf a)
    exact eventCutMatch_unique_right hq hp hQ hP hFull' hS h₁ (eventCutMatch_symm (hf a'))
  have hSurj : Surjective F := by
    intro b
    obtain ⟨a,ha⟩ := hG b
    exact ⟨a,eventCutMatch_unique_right hp hq hP hQ hFull hT (hf a) ha⟩
  have hm (a a') : F (a⊓a') = F a⊓F a' := eventCutMatch_unique_right hp hq hP hQ hFull hT
    (hf (a⊓a')) (eventCutMatch_inf hp hq hP hQ hFull (hf a) (hf a'))
  let E : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν := {
    toEquiv := Equiv.ofBijective F ⟨hInject,hSurj⟩
    map_rel_iff' := fun {a a'} => by
      change F a≤F a' ↔ a≤a'
      rw [← inf_eq_left,← inf_eq_left,← hm]
      exact ⟨fun h => hInject h,congrArg F⟩ }
  refine ⟨E,hf,?_⟩
  intro E' hE'
  apply OrderIso.ext
  funext a
  exact eventCutMatch_unique_right hp hq hP hQ hFull hT (hE' a) (hf a)

#print axioms baseCut_orderIso
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable (hP : ∀ y, (P y).map p=μ) (hQ : ∀ y, (T y).map q=ν)

include hp hP in
theorem physicalPaste_displacement_bound {A : Set X} (hA : MeasurableSet A) (i j : Y) :
    overlapDistance (physicalPaste P p A i j) (P j) ≤ (μ A).toReal := by
  have e : physicalPaste P p A j j = P j := Measure.restrict_add_restrict_compl (hp hA)
  rw [← e,physicalPaste_distance hp hA,overlapDistance_eq_sub_mass]
  have e₀ : overlapDistance ((P j).restrict (p ⁻¹' A)ᶜ) ((P j).restrict (p ⁻¹' A)ᶜ)=0 := by
    simp [overlapDistance]
  rw [e₀,add_zero,← lift_restrict_mass hp hP hA i]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.sub_le _)

include hp hq hP hQ in
theorem matched_cut_mass_le (hFull : GeneratedCompleteLiftFamily P p μ)
    {i j : Y} (hS : P i ⟂ₘ P j)
    (hI : ∀ x y, overlapDistance (T x) (T y)=overlapDistance (P x) (P y))
    {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hm : PhysicalCutMatch P T p q A B) : μ A≤ν B := by
  obtain ⟨w,hw⟩ := physicalPaste_exists hp hP hFull hA i j
  have hw' := (hm i j w).mp hw
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  calc
    _ = overlapDistance (P w) (P j) := (hw ▸ physicalPaste_singular_mass hp hP hS hA).symm
    _ = overlapDistance (T w) (T j) := (hI w j).symm
    _ ≤ _ := hw' ▸ physicalPaste_displacement_bound hq hQ hB i j

include hp hq hP hQ in
/-- The metric part of the original base recovery: the unique Boolean
measure-algebra isomorphism implementing the conjugated physical
pastings also preserves the actual base masses. -/
theorem metricLift_baseMeasureAlgebra [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n)) (hR₂ : μ (R 2)ᶜ=0)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (hI : ∀ y z, overlapDistance (T y) (T z)=overlapDistance (P y) (P z)) :
    ∃! φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
      (∀ a, EventCutMatch P T p q a (φ a)) ∧ ∀ a, (φ a).1 univ=a.1 univ := by
  obtain ⟨i,j,hS⟩ := singularRowsOnCuts_of_rank_two hp hFull hP hR hR₂ univ MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hS
  obtain ⟨k,l,hT⟩ := singularRowsOnCuts_of_rank_two hq hFull' hQ hR' hR'₂ univ MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hT
  have hF (a : EventMeasureAlgebra μ) : ∃ b : EventMeasureAlgebra ν, EventCutMatch P T p q a b := by
    obtain ⟨B,hB,hm⟩ := metricLift_exists_physicalCutMatch hp hq hP hQ hFull hFull' hR' hR'₂ hI a.rep_measurable
    refine ⟨EventMeasureAlgebra.ofSet ν hB,?_⟩
    rw [show a = EventMeasureAlgebra.ofSet μ a.rep_measurable from Subtype.ext a.rep_restrict,
      eventCutMatch_ofSet hp hq hP hQ]
    exact hm
  have hG (b : EventMeasureAlgebra ν) : ∃ a : EventMeasureAlgebra μ, EventCutMatch P T p q a b := by
    obtain ⟨A,hA,hm⟩ := metricLift_exists_physicalCutMatch hq hp hQ hP hFull' hFull hR hR₂
      (fun x y => (hI x y).symm) b.rep_measurable
    refine ⟨EventMeasureAlgebra.ofSet μ hA,?_⟩
    rw [show b = EventMeasureAlgebra.ofSet ν b.rep_measurable from Subtype.ext b.rep_restrict,
      eventCutMatch_ofSet hp hq hP hQ]
    exact fun x y w => (hm x y w).symm
  obtain ⟨φ,hφ,hU⟩ := baseCut_orderIso hp hq hP hQ hFull hFull' hS hT hF hG
  refine ⟨φ,⟨hφ,?_⟩,fun x hx => hU x hx.1⟩
  intro a
  have b := hφ a
  have h₁ := matched_cut_mass_le hp hq hP hQ hFull hS hI a.rep_measurable (φ a).rep_measurable b
  have h₂ := matched_cut_mass_le hq hp hQ hP hFull' hT (fun x y => (hI x y).symm)
    (φ a).rep_measurable a.rep_measurable (eventCutMatch_symm b)
  rw [a.rep_restrict,(φ a).rep_restrict,Measure.restrict_apply MeasurableSet.univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,univ_inter]
  exact le_antisymm h₂ h₁

#print axioms metricLift_baseMeasureAlgebra
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
universe u v w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {W : Type v} [AddCommGroup W] [Module ℝ W]
variable {K : Set V} {L : Set W}

def IsAffineEquivOn (hK : Convex ℝ K) (t : K ≃ L) : Prop :=
  ∀ (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
    (t ⟨a • x.1 + b • y.1,hK x.2 y.2 ha hb hab⟩).1 = a • (t x).1 + b • (t y).1

theorem isAffineEquivOn_symm {hK : Convex ℝ K} {hL : Convex ℝ L} {t : K ≃ L}
    (ht : IsAffineEquivOn hK t) : IsAffineEquivOn hL t.symm := by
  intro x y a b ha hb hab
  let z : L := ⟨a • x.1 + b • y.1,hL x.2 y.2 ha hb hab⟩
  let w : K := ⟨a • (t.symm x).1 + b • (t.symm y).1,hK (t.symm x).2 (t.symm y).2 ha hb hab⟩
  change (t.symm z).1 = w.1
  have e₀ : t w = z := by
    apply Subtype.ext
    change (t w).1 = a • x.1 + b • y.1
    rw [show (t w).1 = _ from ht (t.symm x) (t.symm y) a b ha hb hab,t.apply_symm_apply,t.apply_symm_apply]
  exact congrArg Subtype.val (t.symm_apply_eq.mpr e₀.symm)

variable {ι : Type*} {F : ι → Type w}
variable [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)] {Kf : ∀ i, Set (F i)}

theorem affineEquiv_trans_affineProduct {hK : Convex ℝ K} {hL : Convex ℝ L} {t : K ≃ L}
    (ht : IsAffineEquivOn hK t) {e : L ≃ (∀ i, Kf i)} (he : IsAffineProductOn hL e) :
    IsAffineProductOn hK (t.trans e) := by
  intro x y a b ha hb hab i
  have e₀ : t ⟨a • x.1 + b • y.1,hK x.2 y.2 ha hb hab⟩ =
      ⟨a • (t x).1 + b • (t y).1,hL (t x).2 (t y).2 ha hb hab⟩ := Subtype.ext (ht x y a b ha hb hab)
  change (e (t ⟨_,hK x.2 y.2 ha hb hab⟩) i).1 = a • (e (t x) i).1 + b • (e (t y) i).1
  rw [e₀]
  exact he (t x) (t y) a b ha hb hab i

@[expose] def binarySwitchCoordinate (R : V →ₗ[ℝ] V) (b : Bool) : V →ₗ[ℝ] V :=
  if b then R else LinearMap.id - R

abbrev BinarySwitchFactors (K : Set V) (R : V →ₗ[ℝ] V) (b : Bool) :=
  binarySwitchCoordinate R b '' K

theorem binarySwitchCoordinate_true (R : V →ₗ[ℝ] V) : binarySwitchCoordinate R true = R := rfl

theorem binarySwitchCoordinate_false (R : V →ₗ[ℝ] V) :
    binarySwitchCoordinate R false = LinearMap.id - R := rfl

@[expose] def binarySwitchEquiv (R : V →ₗ[ℝ] V) (hR : IsAffineBinarySwitch K R) :
    K ≃ (∀ b, BinarySwitchFactors K R b) :=
  Equiv.ofBijective (fun x b => ⟨binarySwitchCoordinate R b x,mem_image_of_mem _ x.2⟩) (by
    constructor
    · intro x y h
      have h₀ := congrArg (fun z : ∀ b, BinarySwitchFactors K R b => (z false).1) h
      have h₁ := congrArg (fun z : ∀ b, BinarySwitchFactors K R b => (z true).1) h
      change x.1-R x.1 = y.1-R y.1 at h₀
      change R x.1=R y.1 at h₁
      apply Subtype.ext
      rw [h₁] at h₀
      exact sub_left_inj.mp h₀
    · intro z
      obtain ⟨x,hx,hX⟩ := (z true).2
      obtain ⟨y,hy,hY⟩ := (z false).2
      refine ⟨⟨R x+(y-R y),hR.2 hx hy⟩,?_⟩
      funext b
      apply Subtype.ext
      cases b
      · change R x+(y-R y)-R (R x+(y-R y))=(z false).1
        rw [← hY]
        change _ = y-R y
        simp only [map_add,map_sub,hR.1]
        abel
      · change R (R x+(y-R y))=(z true).1
        rw [← hX]
        simp only [map_add,map_sub,hR.1,sub_self,add_zero,binarySwitchCoordinate_true])

theorem binarySwitchEquiv_affine {hK : Convex ℝ K} (R : V →ₗ[ℝ] V) (hR : IsAffineBinarySwitch K R) :
    IsAffineProductOn hK (binarySwitchEquiv R hR) := by
  intro x y a b ha hb hab i
  change binarySwitchCoordinate R i (a • x.1+b • y.1) =
    a • binarySwitchCoordinate R i x.1 + b • binarySwitchCoordinate R i y.1
  simp only [map_add,map_smul]

theorem binarySwitchEquiv_update (R : V →ₗ[ℝ] V) (hR : IsAffineBinarySwitch K R) (x y : K) :
    ((binarySwitchEquiv R hR).symm
      (Function.update (binarySwitchEquiv R hR y) true (binarySwitchEquiv R hR x true))).1 =
    R x.1 + (y.1-R y.1) := by
  let e := binarySwitchEquiv R hR
  let z : K := ⟨R x.1+(y.1-R y.1),hR.2 x.2 y.2⟩
  suffices e.symm (Function.update (e y) true (e x true)) = z from congrArg Subtype.val this
  apply e.symm_apply_eq.mpr
  funext b
  apply Subtype.ext
  cases b
  · rw [Function.update_of_ne (Bool.false_ne_true)]
    change y.1-R y.1 = R x.1+(y.1-R y.1)-R (R x.1+(y.1-R y.1))
    simp only [map_add,map_sub,hR.1]
    abel
  · rw [Function.update_self]
    change R x.1 = R (R x.1+(y.1-R y.1))
    simp only [map_add,map_sub,hR.1,sub_self,add_zero]

#print axioms binarySwitchEquiv_update
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable (hP : ∀ y, (P y).map p=μ) (hQ : ∀ y, (T y).map q=ν)

instance physicalPaste_isFinite (A : Set X) (x y : Y) : IsFiniteMeasure (physicalPaste P p A x y) := by
  dsimp [physicalPaste]; infer_instance

abbrev signedLiftMember (P : Y → Measure S) [∀ j, IsFiniteMeasure (P j)] (j : Y) : signedLiftSet P :=
  ⟨(P j).toSignedMeasure,⟨j,rfl⟩⟩

include hp in
theorem binarySwitch_basePaste_value
    (hFull : GeneratedCompleteLiftFamily P p μ) {A : Set X} (hA : MeasurableSet A) (x y : Y) :
    ((binarySwitchEquiv (VectorMeasure.restrictₗ (p ⁻¹' A)) (signedLiftSet_baseSwitch hp hP hFull hA)).symm
      (Function.update
        (binarySwitchEquiv (VectorMeasure.restrictₗ (p ⁻¹' A)) (signedLiftSet_baseSwitch hp hP hFull hA) (signedLiftMember P y))
        true (binarySwitchEquiv (VectorMeasure.restrictₗ (p ⁻¹' A)) (signedLiftSet_baseSwitch hp hP hFull hA) (signedLiftMember P x) true))).1 =
      (physicalPaste P p A x y).toSignedMeasure := by
  rw [binarySwitchEquiv_update]
  change (P x).toSignedMeasure.restrict (p ⁻¹' A) +
    ((P y).toSignedMeasure-(P y).toSignedMeasure.restrict (p ⁻¹' A)) =
      ((P x).restrict (p ⁻¹' A)+(P y).restrict (p ⁻¹' A)ᶜ).toSignedMeasure
  rw [Measure.toSignedMeasure_add,← VectorMeasure.restrict_toSignedMeasure (hp hA),
    ← VectorMeasure.restrict_toSignedMeasure (hp hA).compl]
  congr 1
  exact sub_eq_iff_eq_add.mpr ((VectorMeasure.restrict_add_restrict_compl
    (v := (P y).toSignedMeasure) (hp hA)).symm.trans (add_comm _ _))

include hp hq hP hQ in
/-- Arbitrary affine bijections, with no continuity assumption, also
carry actual base pastings to actual base pastings. -/
theorem affineLift_exists_physicalCutMatch [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (t : signedLiftSet P ≃ signedLiftSet T) (ht : IsAffineEquivOn (signedLiftSet_convex hp hP hFull) t)
    (hrow : ∀ j : Y, t (signedLiftMember P j) = signedLiftMember T j)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ B : Set Z, MeasurableSet B ∧ PhysicalCutMatch P T p q A B := by
  let R : SignedMeasure S →ₗ[ℝ] SignedMeasure S := VectorMeasure.restrictₗ (p ⁻¹' A)
  let hR := signedLiftSet_baseSwitch hp hP hFull hA
  let e := binarySwitchEquiv R hR
  let f := t.symm.trans e
  have he : IsAffineProductOn (signedLiftSet_convex hp hP hFull) e := binarySwitchEquiv_affine R hR
  have hti : IsAffineEquivOn (signedLiftSet_convex hq hQ hFull') t.symm := isAffineEquivOn_symm ht
  have hf : IsAffineProductOn (signedLiftSet_convex hq hQ hFull') f := affineEquiv_trans_affineProduct hti he
  obtain ⟨B,hB,h⟩ := affineProductSwitch_is_physical_pasting hq hQ hFull' hR' hR'₂ f hf true
  have htirow (i : Y) : t.symm (signedLiftMember T i) = signedLiftMember P i := t.symm_apply_eq.mpr (hrow i).symm
  refine ⟨B,hB,?_⟩
  intro x y w
  let z := e.symm (Function.update (e (signedLiftMember P y)) true (e (signedLiftMember P x) true))
  have hsource : z.1 = (physicalPaste P p A x y).toSignedMeasure := binarySwitch_basePaste_value hp hP hFull hA x y
  have htarget : (t z).1 = (physicalPaste T q B x y).toSignedMeasure := by
    have h' := h x y
    change (t (e.symm (Function.update (e (t.symm (signedLiftMember T y))) true
      (e (t.symm (signedLiftMember T x)) true)))).1 = _ at h'
    rw [htirow x,htirow y] at h'
    exact h'
  have e₁ : P w=physicalPaste P p A x y ↔ signedLiftMember P w=z :=
    ⟨fun h => Subtype.ext ((Measure.toSignedMeasure_congr h).trans hsource.symm),
      fun h => measure_of_toSigned_eq _ _ ((congrArg Subtype.val h).trans hsource)⟩
  have e₂ : T w=physicalPaste T q B x y ↔ signedLiftMember T w=t z :=
    ⟨fun h => Subtype.ext ((Measure.toSignedMeasure_congr h).trans htarget.symm),
      fun h => measure_of_toSigned_eq _ _ ((congrArg Subtype.val h).trans htarget)⟩
  rw [e₁,e₂,← hrow w]
  exact ⟨congrArg t,fun h => t.injective h⟩

include hp hq hP hQ in
theorem affineLift_baseBooleanAlgebra [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n)) (hR₂ : μ (R 2)ᶜ=0)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (t : signedLiftSet P ≃ signedLiftSet T) (ht : IsAffineEquivOn (signedLiftSet_convex hp hP hFull) t)
    (hrow : ∀ j : Y, t (signedLiftMember P j) = signedLiftMember T j) :
    ∃! φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν, ∀ a, EventCutMatch P T p q a (φ a) := by
  obtain ⟨i,j,hS⟩ := singularRowsOnCuts_of_rank_two hp hFull hP hR hR₂ univ MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hS
  obtain ⟨k,l,hT⟩ := singularRowsOnCuts_of_rank_two hq hFull' hQ hR' hR'₂ univ MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hT
  have hF (a : EventMeasureAlgebra μ) : ∃ b : EventMeasureAlgebra ν, EventCutMatch P T p q a b := by
    obtain ⟨B,hB,hm⟩ := affineLift_exists_physicalCutMatch hp hq hP hQ hFull hFull' hR' hR'₂ t ht hrow a.rep_measurable
    refine ⟨EventMeasureAlgebra.ofSet ν hB,?_⟩
    rw [show a = EventMeasureAlgebra.ofSet μ a.rep_measurable from Subtype.ext a.rep_restrict,
      eventCutMatch_ofSet hp hq hP hQ]
    exact hm
  have hTi : IsAffineEquivOn (signedLiftSet_convex hq hQ hFull') t.symm := isAffineEquivOn_symm ht
  have hrow' (i : Y) : t.symm (signedLiftMember T i) = signedLiftMember P i :=
    t.symm_apply_eq.mpr (hrow i).symm
  have hG (b : EventMeasureAlgebra ν) : ∃ a : EventMeasureAlgebra μ, EventCutMatch P T p q a b := by
    obtain ⟨A,hA,hm⟩ := affineLift_exists_physicalCutMatch hq hp hQ hP hFull' hFull hR hR₂ t.symm hTi hrow' b.rep_measurable
    refine ⟨EventMeasureAlgebra.ofSet μ hA,?_⟩
    rw [show b = EventMeasureAlgebra.ofSet ν b.rep_measurable from Subtype.ext b.rep_restrict,
      eventCutMatch_ofSet hp hq hP hQ]
    exact fun x y z => (hm x y z).symm
  exact baseCut_orderIso hp hq hP hQ hFull hFull' hS hT hF hG

#print axioms affineLift_baseBooleanAlgebra
end
end InvariantsAndUniversality.MeasureGeometry
