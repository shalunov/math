module
public import IU1183Weak
public import Mathlib.Analysis.Normed.Module.HahnBanach
@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Function
open scoped SignedVariation
set_option maxHeartbeats 750000

variable {S Y : Type*} [MeasurableSpace S] (P : Y → Measure S) [∀ i, IsFiniteMeasure (P i)]

/-- The same signed laws in the weak topology of all finite signed measures. -/
def ambientWeakBoundary : Set (WeakSpace ℝ (SignedMeasure S)) :=
  ((toWeakSpace ℝ (SignedMeasure S)) ∘
    (Subtype.val : signedGeneratedBand P → SignedMeasure S)) '' normBoundary P

/-- The ambient norm dual induces the full weak topology of the generated band
on the actual boundary. No closure or completeness of the band is needed. -/
def weakAmbientHomeomorph : weakBoundary P ≃ₜ ambientWeakBoundary P := by
  classical
  let V := signedGeneratedBand P
  let U := WeakSpace.map V.subtypeL
  have hu : Injective U := by
    intro x y h
    apply (toWeakSpace ℝ V).symm.injective
    apply Subtype.ext
    exact (toWeakSpace ℝ (SignedMeasure S)).injective h
  have he : U '' weakBoundary P = ambientWeakBoundary P := by
    rw [weakBoundary,image_image]
    rfl
  let e : weakBoundary P ≃ (U '' weakBoundary P) := Equiv.Set.image U _ hu
  have hf : Continuous e :=
    (U.continuous.comp continuous_subtype_val).subtype_mk _
  have hi : Continuous e.symm := by
    apply continuous_induced_rng.mpr
    apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ V).flip
    intro f
    obtain ⟨g,hg,_⟩ := exists_extension_norm_eq V f
    have hc := (WeakBilin.eval_continuous (topDualPairing ℝ (SignedMeasure S)).flip g).comp
      (continuous_subtype_val (p := (· ∈ U '' weakBoundary P)))
    apply hc.congr
    intro y
    have hy : U (e.symm y).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    change g ((toWeakSpace ℝ (SignedMeasure S)).symm y.1) =
      f ((toWeakSpace ℝ V).symm (e.symm y).1)
    rw [← hy]
    exact hg ((toWeakSpace ℝ V).symm (e.symm y).1)
  exact (Homeomorph.mk e hf hi).trans (Homeomorph.setCongr he)

@[simp] theorem weakAmbientHomeomorph_apply (z : weakBoundary P) :
    (weakAmbientHomeomorph P z).1 = toWeakSpace ℝ (SignedMeasure S)
      ((toWeakSpace ℝ (signedGeneratedBand P)).symm z.1).1 := rfl

#print axioms weakAmbientHomeomorph
#print axioms weakAmbientHomeomorph_apply
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
