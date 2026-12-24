module
public import IUPrintedEntropyRegularizedScalarStock
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology Classical
open MeasureTheory Set Filter
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

abbrev EntropyL1 := Lp ℝ 1 π

def entropyIndicator (J : {s : Set X // MeasurableSet s}) : EntropyL1 π :=
  indicatorConstLp 1 J.property (measure_ne_top π _) (1:ℝ)

def entropyUnitOne : EntropyL1 π :=
  entropyIndicator π ⟨univ,MeasurableSet.univ⟩

theorem entropyIndicator_read (J : {s : Set X // MeasurableSet s}) :
    (entropyIndicator π J : X→ℝ) =ᵐ[π] J.val.indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn

theorem entropyUnitOne_read : (entropyUnitOne π : X→ℝ) =ᵐ[π] fun _ => (1:ℝ) := by
  unfold entropyUnitOne
  simpa only [indicator_univ] using entropyIndicator_read π ⟨univ,MeasurableSet.univ⟩

def entropyUnitInterval : Set (EntropyL1 π) := Icc 0 (entropyUnitOne π)

theorem entropyUnitInterval_iff (a : EntropyL1 π) :
    a ∈ entropyUnitInterval π ↔ ∀ᵐ x ∂π, 0≤a x ∧ a x≤1 := by
  unfold entropyUnitInterval
  rw [mem_Icc,← Lp.coeFn_nonneg,← Lp.coeFn_le]
  constructor
  · rintro ⟨h0,h1⟩
    filter_upwards [h0,h1,entropyUnitOne_read π] with x h0x h1x hux
    exact ⟨h0x,h1x.trans_eq hux⟩
  · intro h
    refine ⟨h.mono fun _ hx=>hx.1,?_⟩
    filter_upwards [h,entropyUnitOne_read π] with x hx hu
    exact hx.2.trans_eq hu.symm

theorem entropyUnitInterval_convex : Convex ℝ (entropyUnitInterval π) := by
  intro a ha b hb r s hr hs hrs
  apply (entropyUnitInterval_iff π _).mpr
  filter_upwards [(entropyUnitInterval_iff π _).mp ha,(entropyUnitInterval_iff π _).mp hb,
    Lp.coeFn_add (r • a) (s • b),Lp.coeFn_smul r a,Lp.coeFn_smul s b]
    with x hax hbx he hfa hfb
  rw [he,Pi.add_apply,hfa,hfb,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg hr hax.1) (mul_nonneg hs hbx.1),
    (add_le_add (mul_le_mul_of_nonneg_left hax.2 hr) (mul_le_mul_of_nonneg_left hbx.2 hs)).trans_eq
      (by simpa only [mul_one] using hrs)⟩

theorem entropyIndicator_mem_unit (J : {s : Set X // MeasurableSet s}) :
    entropyIndicator π J ∈ entropyUnitInterval π := by
  apply (entropyUnitInterval_iff π _).mpr
  filter_upwards [entropyIndicator_read π J] with x hx
  rw [hx]
  by_cases h : x ∈ J.val <;> simp [h]

def entropyFiniteHull (I : Set {s : Set X // MeasurableSet s}) : Set (EntropyL1 π) :=
  convexHull ℝ ((entropyIndicator π) '' I)

def entropyClosedHull (I : Set {s : Set X // MeasurableSet s}) : Set (EntropyL1 π) :=
  closure (entropyFiniteHull π I)

theorem entropyClosedHull_closed (I : Set {s : Set X // MeasurableSet s}) :
    IsClosed (entropyClosedHull π I) := isClosed_closure

theorem entropyClosedHull_convex (I : Set {s : Set X // MeasurableSet s}) :
    Convex ℝ (entropyClosedHull π I) := (convex_convexHull ℝ _).closure

theorem entropyClosedHull_subset_unit (I : Set {s : Set X // MeasurableSet s}) :
    entropyClosedHull π I ⊆ entropyUnitInterval π := by
  apply closure_minimal _ isClosed_Icc
  apply convexHull_min _ (entropyUnitInterval_convex π)
  rintro _ ⟨J,_,rfl⟩
  exact entropyIndicator_mem_unit π J

theorem entropyClosedHull_nonempty {I : Set {s : Set X // MeasurableSet s}} (hI : I.Nonempty) :
    (entropyClosedHull π I).Nonempty :=
  ((hI.image (entropyIndicator π)).mono (subset_convexHull ℝ _)).mono subset_closure

def regularizedLogIntegral (ε : ℝ) (a : EntropyL1 π) : ℝ :=
  ∫ x, regularizedLogLoss ε (a x) ∂π

theorem regularizedLogLoss_integrable {ε : ℝ} (hε : 0<ε) {a : EntropyL1 π}
    (ha : a ∈ entropyUnitInterval π) :
    Integrable (fun x => regularizedLogLoss ε (a x)) π := by
  have hm : AEStronglyMeasurable (fun x => regularizedLogLoss ε (a x)) π := by
    have h : Measurable (regularizedLogLoss ε) := by unfold regularizedLogLoss; fun_prop
    exact (h.comp_aemeasurable (Lp.aestronglyMeasurable a).aemeasurable).aestronglyMeasurable
  apply Integrable.of_bound hm (regularizedLogLoss ε 0)
  filter_upwards [(entropyUnitInterval_iff π a).mp ha] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (regularizedLogLoss_nonneg hε hx.1 hx.2)]
  exact regularizedLogLoss_le_at_zero hε hx.1

omit [IsProbabilityMeasure π] in
theorem entropyL1_dist_eq (a b : EntropyL1 π) :
    dist a b = ∫ x, |a x-b x| ∂π := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a b] with x hx
  rw [hx,Pi.sub_apply,Real.norm_eq_abs]

theorem regularizedLogIntegral_diff_bound {ε : ℝ} (hε : 0<ε) {a b : EntropyL1 π}
    (ha : a∈entropyUnitInterval π) (hb : b∈entropyUnitInterval π) :
    |regularizedLogIntegral π ε a - regularizedLogIntegral π ε b| ≤ dist a b / ε := by
  have hi := regularizedLogLoss_integrable π hε ha
  have hj := regularizedLogLoss_integrable π hε hb
  have hab : Integrable (fun x => a x-b x) π :=
    (L1.integrable_coeFn a).sub (L1.integrable_coeFn b)
  unfold regularizedLogIntegral
  rw [← integral_sub hi hj,← Real.norm_eq_abs,entropyL1_dist_eq,← integral_div]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hi.sub hj).norm
    (show Integrable (fun x => |a x-b x|/ε) π from hab.abs.div_const ε) ?_)
  filter_upwards [(entropyUnitInterval_iff π _).mp ha,(entropyUnitInterval_iff π _).mp hb]
    with x hx hy
  simpa only [Real.norm_eq_abs] using regularizedLogLoss_lipschitz hε hx.1 hy.1

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.entropyClosedHull_subset_unit
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.regularizedLogIntegral_diff_bound
