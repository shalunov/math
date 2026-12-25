module

public import IU1143ChangingTheBaseNominalRadon
public import IU1143ChangingTheBaseOriginalFiniteACRegularity
public import Solution
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import all PrintedCompactRadonKernel

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
noncomputable section

private theorem exchangeDensity1143 {S : Type*} [MeasurableSpace S]
    {u r : Measure S} [IsFiniteMeasure u] [IsFiniteMeasure r]
    (hu : u ≪ r) {s : S → ℝ≥0∞} (hs : Measurable s) :
    (∫⁻ x, u.rnDeriv r x ∂r.withDensity s) = ∫⁻ x, s x ∂u := by
  have hd := Measure.measurable_rnDeriv u r
  calc
    _ = ∫⁻ x, (s * u.rnDeriv r) x ∂r :=
      lintegral_withDensity_eq_lintegral_mul r hs hd
    _ = ∫⁻ x, (u.rnDeriv r * s) x ∂r := by rw [mul_comm s]
    _ = ∫⁻ x, s x ∂r.withDensity (u.rnDeriv r) :=
      (lintegral_withDensity_eq_lintegral_mul r hd hs).symm
    _ = _ := by rw [Measure.withDensity_rnDeriv_eq u r hu]

variable {X Y Z : Type*}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]

local instance (priority := 10000) marginalPairMS {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] : MeasurableSpace (U × V) := borel _
local instance (priority := 10000) marginalPairBorel {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] : BorelSpace (U × V) := ⟨rfl⟩

/-- On a compact event, restriction followed by projection reads the
actual mass of each coin section. -/
theorem coinProduct_compact_read (m : Measure X) [IsFiniteMeasure m] [m.Regular]
    (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    {H : Set (X × Z)} (hH : IsCompact H) :
    ((coinProduct m η).restrict H).map Prod.fst =
      m.withDensity (fun x => η (compactRadonSection H x)) := by
  ext B hB
  rw [Measure.map_apply continuous_fst.measurable hB,
    Measure.restrict_apply (continuous_fst.measurable hB), Set.inter_comm,
    withDensity_apply _ hB]
  have h := compact_radon_chart_left_restrict (fun _ : X => η) m (M := 1)
    (fun _ => by simp) (literalConstantCoinChart_continuous η) B hB H hH
  rw [Measure.restrict_apply hH.measurableSet] at h
  exact h

/-- Projecting a target cut to the original slot pulls back its RN density
from the old base. Equality is on the entire Borel space, by uniqueness
on all compact events. -/
theorem coinProduct_cut_forget (a : Measure (X × Y)) [IsFiniteMeasure a] [a.Regular]
    (m : Measure X) [IsFiniteMeasure m] [m.Regular] (ha : a.map Prod.fst = m)
    (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    {C : Set Y} (hC : MeasurableSet C) :
    ((coinProduct a η).restrict (coupledTargetBase ⁻¹' C)).map forgetCoupledBase =
      baseDensityRow Prod.fst m (coinProduct m η) ((a.restrict (Prod.snd ⁻¹' C)).map Prod.fst) := by
  let r := coinProduct m η
  let ρ := coinProduct a η
  let p : (X × Y) × Z → X × Z := forgetCoupledBase
  let q : (X × Y) × Z → Y := coupledTargetBase
  let β := (a.restrict (Prod.snd ⁻¹' C)).map Prod.fst
  have hp : Continuous p := continuous_forgetCoupledBase
  have hβ : β ≪ m :=
    ((Measure.map_mono Measure.restrict_le_self continuous_fst.measurable).trans_eq
      ha : β ≤ m).absolutelyContinuous
  have hr : r.map Prod.fst = m := coinProduct_map_fst m η
  let v := baseDensityRow Prod.fst m r β
  let _ : IsFiniteMeasure v := baseDensityRow_finite continuous_fst.measurable hr hβ
  let _ : v.Regular := finiteAC_regular_of_finite_regular (baseDensityRow_AC Prod.fst m r β)
  let t := ρ.restrict (q ⁻¹' C)
  let _ : t.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top ρ _)
  let _ : (t.map p).InnerRegular := Measure.InnerRegular.map_of_continuous hp
  let _ : (t.map p).InnerRegularCompactLTTop :=
    ⟨fun _ h _ hr₀ => Measure.InnerRegular.innerRegular h.1 _ hr₀⟩
  let _ : (t.map p).Regular := by infer_instance
  change t.map p = v
  apply radon_law_unique_from_compact_sections
  intro H hH
  let s (x : X) := η (compactRadonSection H x)
  have hs : Measurable s :=
    compact_radon_chart_integral_measurable (fun _ : X => η) (M := 1)
      (fun _ => by simp) (literalConstantCoinChart_continuous η) H hH
  have hH' : IsCompact (p ⁻¹' H) := (hH.isClosed.preimage hp).isCompact
  have hRead : t (p ⁻¹' H) = ∫⁻ w, s w.1 ∂a.restrict (Prod.snd ⁻¹' C) :=
    compact_radon_chart_left_restrict (fun _ : X × Y => η) a (M := 1)
      (fun _ => by simp) (literalConstantCoinChart_continuous η) (Prod.snd ⁻¹' C)
      (continuous_snd.measurable hC) (p ⁻¹' H) hH'
  have hm : (r.restrict H).map Prod.fst = m.withDensity s :=
    coinProduct_compact_read m η hH
  calc
    t.map p H = t (p ⁻¹' H) := Measure.map_apply hp.measurable hH.measurableSet
    _ = ∫⁻ w, s w.1 ∂a.restrict (Prod.snd ⁻¹' C) := hRead
    _ = ∫⁻ x, s x ∂β := (lintegral_map hs continuous_fst.measurable).symm
    _ = ∫⁻ x, β.rnDeriv m x ∂m.withDensity s := (exchangeDensity1143 hβ hs).symm
    _ = ∫⁻ x, β.rnDeriv m x ∂(r.restrict H).map Prod.fst := by rw [hm]
    _ = ∫⁻ w, β.rnDeriv m w.1 ∂r.restrict H :=
      lintegral_map (Measure.measurable_rnDeriv β m) continuous_fst.measurable
    _ = v H := (withDensity_apply (β.rnDeriv m ∘ Prod.fst) hH.measurableSet).symm

/-- Insert the old density along the projection forgetting the second
base, using the same clipped joint Radon reference. -/
def insertCoupledSummand (α : Measure (X × Y)) [IsFiniteMeasure α]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (η : Measure Z) [IsProbabilityMeasure η]
    (u : Measure (X × Z)) : Measure ((X × Y) × Z) :=
  baseDensityRow forgetCoupledBase (coinProduct (μ.restrict A) η) (coupledSummand α A η) u

/-- The inserted lift has the target marginal given by the original
source marginal density pulled back to the clipped joint base. -/
theorem insertCoupledSummand_target_marginal (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (hx : α.map Prod.fst = μ)
    (A : Set X) (hA : MeasurableSet A) (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    (u : Measure (X × Z)) [IsFiniteMeasure u] (hu : u ≪ coinProduct (μ.restrict A) η) :
    (insertCoupledSummand α μ A η u).map coupledTargetBase =
      (baseDensityRow Prod.fst (μ.restrict A) (α.restrict (Prod.fst ⁻¹' A))
        (u.map Prod.fst)).map Prod.snd := by
  let a := α.restrict (Prod.fst ⁻¹' A)
  let m := μ.restrict A
  let _ : a.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top α _)
  let _ : m.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top μ _)
  have ha : a.map Prod.fst = m := by
    unfold a m
    rw [← Measure.restrict_map continuous_fst.measurable hA, hx]
  let r := coinProduct m η
  let ρ := coinProduct a η
  let p : (X × Y) × Z → X × Z := forgetCoupledBase
  let q : (X × Y) × Z → Y := coupledTargetBase
  have hp : Measurable p := continuous_forgetCoupledBase.measurable
  have hq : Measurable q := continuous_coupledTargetBase.measurable
  let v := u.map Prod.fst
  have hv : v ≪ m := by
    have h : v ≪ r.map Prod.fst := hu.map_of_aemeasurable continuous_fst.measurable.aemeasurable
    rw [show r.map Prod.fst = m from coinProduct_map_fst m η] at h
    exact h
  ext C hC
  let t := ρ.restrict (q ⁻¹' C)
  let β := (a.restrict (Prod.snd ⁻¹' C)).map Prod.fst
  have hβ : β ≪ m :=
    ((Measure.map_mono Measure.restrict_le_self continuous_fst.measurable).trans_eq
      ha : β ≤ m).absolutelyContinuous
  have hcut : t.map p = r.withDensity (β.rnDeriv m ∘ Prod.fst) :=
    coinProduct_cut_forget a m ha η hC
  have hf : Measurable (β.rnDeriv m ∘ (Prod.fst : X × Z → X)) :=
    (Measure.measurable_rnDeriv _ _).comp continuous_fst.measurable
  rw [Measure.map_apply hq hC, Measure.map_apply continuous_snd.measurable hC]
  calc
    insertCoupledSummand α μ A η u (q ⁻¹' C) = ∫⁻ z, u.rnDeriv r (p z) ∂t :=
      withDensity_apply (u.rnDeriv r ∘ p) (hq hC)
    _ = ∫⁻ x, u.rnDeriv r x ∂t.map p := (lintegral_map (Measure.measurable_rnDeriv _ _) hp).symm
    _ = ∫⁻ x, u.rnDeriv r x ∂r.withDensity (β.rnDeriv m ∘ Prod.fst) := by rw [hcut]
    _ = ∫⁻ w, β.rnDeriv m w.1 ∂u := exchangeDensity1143 hu hf
    _ = ∫⁻ x, β.rnDeriv m x ∂v :=
      (lintegral_map (Measure.measurable_rnDeriv _ _) continuous_fst.measurable).symm
    _ = ∫⁻ x, v.rnDeriv m x ∂m.withDensity (β.rnDeriv m) :=
      (exchangeDensity1143 hv (Measure.measurable_rnDeriv _ _)).symm
    _ = ∫⁻ x, v.rnDeriv m x ∂β := by rw [Measure.withDensity_rnDeriv_eq _ _ hβ]
    _ = ∫⁻ w, v.rnDeriv m w.1 ∂a.restrict (Prod.snd ⁻¹' C) :=
      lintegral_map (Measure.measurable_rnDeriv _ _) continuous_fst.measurable
    _ = baseDensityRow Prod.fst m a v (Prod.snd ⁻¹' C) :=
      (withDensity_apply (v.rnDeriv m ∘ Prod.fst) (continuous_snd.measurable hC)).symm

#print axioms coinProduct_compact_read
#print axioms coinProduct_cut_forget
#print axioms insertCoupledSummand_target_marginal
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
