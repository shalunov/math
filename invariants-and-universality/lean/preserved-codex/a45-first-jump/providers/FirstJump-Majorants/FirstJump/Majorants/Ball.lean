import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.ClopenBox

/-!
# Weak compactness of the bounded candidate majorants

Work on the dual ball and recover L² vectors by the real Riesz isometry.
Clopen integrals separate these vectors. Thus on the ball they induce exactly
the weak topology, by compactness. No choice of representatives is involved.
-/

noncomputable section
namespace FirstJump.Majorants

open Set MeasureTheory TopologicalSpace Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)

abbrev Ball := ↥((WeakDual.toStrongDual : WeakDual ℝ (Lp ℝ 2 ν) ≃ₗ[ℝ] _) ⁻¹'
  Metric.closedBall 0 1)

instance ballCompact : CompactSpace (Ball ν) :=
  isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall _ _)

variable {ν}

def vector (q : Ball ν) : Lp ℝ 2 ν :=
  (toDual ℝ (Lp ℝ 2 ν)).symm (WeakDual.toStrongDual q.val)

theorem vector_inner (q : Ball ν) (g : Lp ℝ 2 ν) : ⟪vector q, g⟫_ℝ = q.val g :=
  toDual_symm_apply

theorem vector_weak (g : Lp ℝ 2 ν) : Continuous fun q : Ball ν => ⟪vector q, g⟫_ℝ := by
  simp_rw [vector_inner]
  exact (WeakDual.eval_continuous g).comp continuous_subtype_val

theorem vector_injective : Function.Injective (vector (ν := ν)) := by
  intro a b e
  exact Subtype.ext (WeakDual.toStrongDual.injective ((toDual ℝ _).symm.injective e))

theorem vector_norm (q : Ball ν) : ‖vector q‖ ≤ 1 := by
  simpa only [vector, LinearIsometryEquiv.norm_map, mem_preimage, Metric.mem_closedBall, dist_zero_right]
    using q.property

def pack (f : Lp ℝ 2 ν) (hf : ‖f‖ ≤ 1) : Ball ν :=
  ⟨StrongDual.toWeakDual (toDual ℝ _ f), by
    change toDual ℝ _ f ∈ Metric.closedBall 0 1
    simpa using hf⟩

@[simp] theorem vector_pack (f : Lp ℝ 2 ν) (hf : ‖f‖ ≤ 1) : vector (pack f hf) = f :=
  (toDual ℝ _).symm_apply_apply f

variable [IsProbabilityMeasure ν]

theorem vector_integrable (q : Ball ν) : Integrable (vector q) ν :=
  (Lp.memLp _).integrable (by norm_num)

theorem pack_of_unit {f : Ω → ℝ} (hf : AEStronglyMeasurable f ν)
    (hb : ∀ x, f x ∈ Icc 0 1) : ∃ q : Ball ν, (vector q : Ω → ℝ) =ᵐ[ν] f := by
  have b : ∀ᵐ x ∂ν, ‖f x‖ ≤ 1 := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2
  have h : MemLp f 2 ν := MemLp.of_bound hf 1 b
  have hn : ‖h.toLp f‖ ≤ 1 := by
    have bh : ∀ᵐ x ∂ν, ‖h.toLp f x‖ ≤ 1 := by
      filter_upwards [h.coeFn_toLp, b] with x hx bx
      exact hx.symm ▸ bx
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one bh
  exact ⟨pack _ hn, by rw [vector_pack]; exact h.coeFn_toLp⟩

theorem vector_cont_setIntegral {s : Set Ω} (hs : MeasurableSet s) :
    Continuous fun q : Ball ν => ∫ x in s, vector q x ∂ν := by
  have hw := vector_weak (indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ))
  simp_rw [real_inner_comm _ (vector _), L2.inner_indicatorConstLp_one] at hw
  exact hw

theorem vector_cont_integral :
    Continuous fun q : Ball ν => ∫ x, vector q x ∂ν := by
  simpa using vector_cont_setIntegral (ν := ν) MeasurableSet.univ

variable [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [SecondCountableTopology Ω] [TotallyDisconnectedSpace Ω]

/-- Equality of cylinder data, extended to the Borel σ-algebra. -/
theorem vector_ext {q r : Ball ν}
    (h : ∀ s : Clopens Ω, (∫ x in (s : Set Ω), vector q x ∂ν) =
      ∫ x in (s : Set Ω), vector r x ∂ν) : q = r := by
  have ht : (∫ x, vector q x ∂ν) = ∫ x, vector r x ∂ν := by
    simpa using h ⊤
  have he : ∀ s : Set Ω, MeasurableSet s →
      (∫ x in s, vector q x ∂ν) = ∫ x in s, vector r x ∂ν := by
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => (∫ x in s, vector q x ∂ν) = ∫ x in s, vector r x ∂ν)
      (BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom)
      (fun _ a _ b _ => IsClopen.inter a b) (by simp) (fun s hs => h ⟨s,hs⟩) ?_ ?_
    · intro s hs ih
      rw [setIntegral_compl hs (vector_integrable q), setIntegral_compl hs (vector_integrable r),
        ht, ih]
    · intro f hd hf ih
      rw [integral_iUnion hf hd (vector_integrable q).integrableOn,
          integral_iUnion hf hd (vector_integrable r).integrableOn]
      exact tsum_congr ih
  exact vector_injective (Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (vector_integrable q) (vector_integrable r) fun s hs _ => he s hs))

theorem continuous_ball {Y : Type} [TopologicalSpace Y] (f : Y → Ball ν)
    (h : ∀ s : Clopens Ω, Continuous fun y => ∫ x in (s : Set Ω), vector (f y) x ∂ν) :
    Continuous f := by
  let e : Ball ν → Clopens Ω → ℝ := fun q s => ∫ x in (s : Set Ω), vector q x ∂ν
  have hcont : Continuous e :=
    continuous_pi fun s => vector_cont_setIntegral s.isClopen.isOpen.measurableSet
  have hinj : Function.Injective e := fun _ _ he => vector_ext (congrFun he)
  exact (hcont.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr (continuous_pi h)

end FirstJump.Majorants

