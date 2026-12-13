module

public import Minkowski50.Step50
public import Minkowski50.Packing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

open MeasureTheory Matrix Finset Real Metric Set Filter Topology
open scoped ENNReal
namespace Inhomogeneous
variable {n : ℕ}

lemma det_abs_ne {A : Mat n} (h : |A.det| = 1) : A.det ≠ 0 := by
  intro hz
  simp [hz] at h

lemma eImage_injective {A : Mat n} (h : A.det ≠ 0) : Function.Injective (eImage A) :=
  (WithLp.toLp_injective 2).comp (Matrix.mulVec_injective_of_isUnit
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)))

lemma eImage_preserving {A : Mat n} (h : |A.det| = 1) :
    MeasurePreserving (eImage A) volume volume := by
  refine (PiLp.volume_preserving_toLp (Fin n)).comp
    (show MeasurePreserving A.toLin' volume volume from ⟨?_,?_⟩)
  · exact (continuous_const.matrix_mulVec continuous_id).measurable
  · rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (det_abs_ne h),abs_inv,h,inv_one,
      ENNReal.ofReal_one,one_smul]

noncomputable section
abbrev stdLat (n : ℕ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
abbrev dom (n : ℕ) := ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))

lemma stdLat_integer (g : stdLat n) : ZVec (g:Vec n) := by
  intro i
  have h := ZSpan.repr_floor_apply (Pi.basisFun ℝ (Fin n)) (g:Vec n) i
  rw [ZSpan.floor_eq_self_of_mem _ _ g.property, Pi.basisFun_repr] at h
  exact ⟨_,h⟩

lemma volume_dom (n : ℕ) : volume (dom n) = 1 := by
  rw [dom,ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
  simp

lemma density_bound {A : Mat n} (hA : |A.det| = 1)
    {f : Euc n → ℝ} (hf : Integrable f volume) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Vec n, ∀ S : Finset (stdLat n), ∑ g ∈ S, f (eImage A ((g : Vec n) + x)) ≤ c) :
    (∫ x, f x) ≤ c := by
  have hp := eImage_preserving hA
  have hi : Integrable (fun x => f (eImage A x)) volume := (hp.integrable_comp hf.1).mpr hf
  let _ : VAddInvariantMeasure (stdLat n) (Vec n) volume :=
    inferInstanceAs (VAddInvariantMeasure (stdLat n).toAddSubgroup (Vec n) volume)
  have hdom : IsAddFundamentalDomain (stdLat n) (dom n) volume :=
    ZSpan.isAddFundamentalDomain _ _
  rw [← hp.integral_comp (hp.measurable.measurableEmbedding
    (eImage_injective (det_abs_ne hA))) f, hdom.integral_eq_tsum'' _ hi]
  refine tsum_le_of_sum_le' hc ?_
  intro S
  have hj : ∀ g ∈ S, Integrable (fun x => f (eImage A (g +ᵥ x))) (volume.restrict (dom n)) :=
    fun g _ => (hi.comp_add_left (g : Vec n)).integrableOn
  rw [← integral_finsetSum S hj]
  calc
    _ ≤ ∫ _x : Vec n in dom n, c :=
      integral_mono (integrable_finsetSum _ hj)
        (integrableOn_const (by rw [volume_dom]; exact ENNReal.one_ne_top)) (fun x => h x S)
    _ = c := by rw [setIntegral_const,measureReal_def,volume_dom,ENNReal.toReal_one,one_smul]

lemma short_nonneg (A : Mat n) : 0 ≤ short A := by
  unfold short
  by_cases hb : {r : ℝ | ∃ z : Vec n, ZVec z ∧ z ≠ 0 ∧ squared (A *ᵥ z) = r}.Nonempty
  · refine le_csInf hb ?_
    rintro r ⟨z,_,_,rfl⟩
    exact sq_nonnegative _
  · simp [Set.not_nonempty_iff_eq_empty.mp hb]

lemma short_le (A : Mat n) {z : Vec n} (hz : ZVec z) (hne : z ≠ 0) :
    short A ≤ squared (A *ᵥ z) := by
  refine csInf_le ?_ ⟨z,hz,hne,rfl⟩
  refine ⟨0,?_⟩
  rintro r ⟨x,_,_,rfl⟩
  exact sq_nonnegative _

lemma lattice_pack {A : Mat n} (hA : |A.det| = 1) (hc : 0 < short A) :
    (∫ x : Euc n, max (short A - 2*‖x‖^2) 0) ≤ short A := by
  refine density_bound hA ?_ hc.le ?_
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.of_support_subset_isCompact (isCompact_closedBall 0 (√(short A))) ?_)
    intro x hx
    simp only [Function.mem_support,ne_eq] at hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (by
      by_contra! h
      exact hx (max_eq_right (by linarith)))
  · intro x S
    have sep : ∀ g ∈ S, ∀ k ∈ S, g ≠ k → short A ≤ dist
        (eImage A (g : Vec n)) (eImage A (k : Vec n)) ^ 2 := by
      intro g _ k _ h
      rw [sq_dist_iff]
      exact short_le A ((stdLat_integer g).sub (stdLat_integer k)) (sub_ne_zero.mpr
        (fun h' => h (Subtype.ext h')))
    have h := packing S (fun g => eImage A (g:Vec n)) (-(eImage A x)) (short A) hc sep
    apply le_trans _ h
    refine sum_le_sum fun g _ => le_of_eq ?_
    rw [dist_comm,dist_eq_norm,sub_neg_eq_add]
    simp [eImage,Matrix.mulVec_add,WithLp.toLp_add]

end
end Inhomogeneous
