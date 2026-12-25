module

public import IU1143ChangingTheBasePrincipalChart
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
noncomputable section

def coinEvents1143 (X : Type*) [TopologicalSpace X] : ConcreteSetAlgebra X where
  events := {C | IsClopen C}
  empty_mem := isClopen_empty
  compl_mem := fun _ h => IsClopen.compl h
  union_mem := fun _ _ h g => IsClopen.union h g

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

theorem coinStoneHomeo1143
    (hZ : IsTopologicalBasis {D : Set Z | IsClopen D}) :
    ∃ E : Z ≃ₜ RawStoneSpace (coinEvents1143 Z),
      ∀ z, E z = rawStonePoint (coinEvents1143 Z) z := by
  let T := coinEvents1143 Z
  let p := rawStonePoint T
  have hp : Continuous p := by
    apply (rawStoneHat_basis T).continuous_iff.mpr
    rintro _ ⟨U,rfl⟩
    unfold p
    rw [rawStoneHat_preimage]
    exact (show IsClopen _ from U.2).isOpen
  have hi : Injective p := by
    intro x y e
    by_contra hne
    obtain ⟨U,hU,hx,hy⟩ := hZ.exists_subset_of_mem_open
      (show x ∈ ({y} : Set Z)ᶜ from hne) isClosed_singleton.isOpen_compl
    let C : T.Event := ⟨U,hU⟩
    have h : p x ∈ rawStoneHat T C := (rawStoneHat_at_point T C x).mpr hx
    rw [e] at h
    exact hy ((rawStoneHat_at_point T C y).mp h) rfl
  have hs : Surjective p := by
    intro z
    have hz : z ∈ closure (range p) := rawStonePoint_dense T z
    rwa [(isCompact_range hp).isClosed.closure_eq] at hz
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p ⟨hi,hs⟩) hp, fun _ => rfl⟩

/-- Radon extension on the same coin carrier, with equality on the entire
clopen-generated field. -/
theorem coinRadonRepresentative1143
    (hZ : IsTopologicalBasis {D : Set Z | IsClopen D})
    (e : @Measure Z (clopenSigma Z)) [@IsProbabilityMeasure _ (clopenSigma Z) e] :
    ∃ η : @Measure Z (borel Z), @IsProbabilityMeasure _ (borel Z) η ∧
      @Measure.Regular _ (borel Z) _ η ∧ η.trim clopenSigma_le_borel = e := by
  let T := coinEvents1143 Z
  let R := RawStoneSpace T
  let _ : MeasurableSpace R := borel _
  let _ : BorelSpace R := ⟨rfl⟩
  let _ : MeasurableSpace Z := clopenSigma _
  let c : FinitePositiveEventCharge T :=
    { value := fun U => e U.val
      empty := measure_empty
      finite_univ := measure_ne_top _ _
      add_disjoint := fun _ V h => measure_union h (clopenSigma_basic V.2) }
  let ρ : Measure R := (rawChargeRadon c).1
  let _ : IsFiniteMeasure ρ := inferInstanceAs
    (IsFiniteMeasure ((rawChargeRadon c).1 : Measure R))
  let _ : ρ.Regular := (rawChargeRadon c).2
  obtain ⟨E,hE⟩ := coinStoneHomeo1143 hZ
  let _ : MeasurableSpace Z := borel _
  let _ : BorelSpace Z := ⟨rfl⟩
  let η := ρ.map E.symm
  let _ : η.InnerRegular := Measure.InnerRegular.map_of_continuous E.symm.continuous
  have hη (U : Set Z) (hU : IsClopen U) : η U = e U := by
    let C : T.Event := ⟨U,hU⟩
    have h : E.symm ⁻¹' U = rawStoneHat T C := by
      ext x
      obtain ⟨z,rfl⟩ := E.surjective x
      rw [mem_preimage,E.symm_apply_apply,hE]
      exact (rawStoneHat_at_point T C z).symm
    exact (Measure.map_apply E.symm.continuous.measurable hU.isOpen.measurableSet).trans
      ((congrArg (fun A => ρ A) h).trans (rawChargeRadon_hat c C))
  refine ⟨η, ⟨(hη _ isClopen_univ).trans (measure_univ (μ := e))⟩,
    regular_of_finite_innerRegular _, ?_⟩
  have h (U : Set Z) (hU : IsClopen U) : η.trim clopenSigma_le_borel U = e U :=
    (trim_measurableSet_eq _ (clopenSigma_basic hU)).trans (hη _ hU)
  exact ext_of_generate_finite _ rfl (clopenPi1143 Z) h (h _ isClopen_univ)

#print axioms coinStoneHomeo1143
#print axioms coinRadonRepresentative1143
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
