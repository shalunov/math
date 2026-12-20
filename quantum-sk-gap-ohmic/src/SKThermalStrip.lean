module
public import SKDifference
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Complex Matrix Asymptotics
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Mat ι} (F : Frame A)

theorem energy_join (A : Mat ι) (a b : ℂ) :
    energyExp A a * energyExp A b = energyExp A (a+b) := by
  unfold energyExp
  rw [add_smul]
  exact (NormedSpace.exp_add_of_commute
    (((Commute.refl A).smul_left a).smul_right b)).symm

theorem col_bound {U : Mat ι} (h : star U * U = 1) (i j : ι) : ‖U i j‖ ≤ 1 := by
  have e := congrArg (fun M : Mat ι => M j j) h
  simp only [Matrix.mul_apply,Matrix.star_apply,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,one_apply_eq,
    ← Complex.ofReal_sum] at e
  have q : ∑ a, ‖U a j‖^2 = 1 := by exact_mod_cast e
  have k := (single_le_sum (f := fun a => ‖U a j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans q.le
  nlinarith

theorem iso_mul {U V : Mat ι} (h : star U * U = 1) (g : star V * V = 1) :
    star (U*V) * (U*V) = 1 := by rw [star_mul,Matrix.mul_assoc,← Matrix.mul_assoc (star U),h,one_mul,g]

include F

theorem phase_iso {z : ℂ} (hz : z.re = 0) : star (energyExp A z) * energyExp A z = 1 := by
  rw [exp_diag F,Frame.star_fc,Frame.fc,Frame.fc,← map_mul,diagonal_mul_diagonal]
  have e : (fun i => star (Complex.exp (z * F.E i)) * Complex.exp (z * F.E i)) =
      (fun _ => (1 : ℂ)) := by
    funext i
    rw [Complex.star_def,← Complex.exp_conj,← Complex.exp_add,
      show (starRingEnd ℂ) (z * (F.E i : ℂ)) + z * F.E i = 0 by
        apply Complex.ext <;> simp [hz],Complex.exp_zero]
  rw [e,diagonal_one,map_one]

theorem one_hot {z : ℂ} {β : ℝ} (hz : z.re = -β) {U : Mat ι} (h : star U * U = 1) :
    ‖trace (energyExp A z * U)‖ ≤ partition F β := by
  have e : star (F.entry U) * F.entry U = 1 := by
    rw [Frame.entry,← map_star,← map_mul,h,map_one]
  rw [exp_diag F,Frame.fc,show U = F.change (F.entry U) from
    (F.change.apply_symm_apply U).symm,← map_mul,Frame.tr_change,trace,partition]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [diag_apply,diagonal_mul,norm_mul,Complex.norm_exp,Complex.mul_re,hz,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (col_bound e _ _)

theorem two_expand (U B : Mat ι) (a b : ℂ) :
    trace (energyExp A a * U * energyExp A b * B) =
      ∑ i, ∑ j, Complex.exp (a * F.E i) * F.entry U i j *
        Complex.exp (b * F.E j) * F.entry B j i := by
  rw [exp_diag F,exp_diag F,Frame.fc,Frame.fc,
    show U = F.change (F.entry U) from (F.change.apply_symm_apply U).symm,
    show B = F.change (F.entry B) from (F.change.apply_symm_apply B).symm,
    ← map_mul,← map_mul,← map_mul,Frame.tr_change]
  simp only [trace,diag_apply,Matrix.mul_apply,Matrix.diagonal_apply,ite_mul,mul_ite,
    zero_mul,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [Frame.entry]

theorem strip_pair (U B : Mat ι) (c z : ℂ) {R : ℝ} (hl : c.re ≤ z.re) (hr : z.re ≤ 0)
    (a : ∀ u : ℂ, u.re = c.re →
      ‖trace (energyExp A u * U * energyExp A (c-u) * B)‖ ≤ R)
    (b : ∀ u : ℂ, u.re = 0 →
      ‖trace (energyExp A u * U * energyExp A (c-u) * B)‖ ≤ R) :
    ‖trace (energyExp A z * U * energyExp A (c-z) * B)‖ ≤ R := by
  rcases eq_or_lt_of_le (hl.trans hr) with he|he
  · exact b z (le_antisymm hr (he ▸ hl))
  let f (u : ℂ) := trace (energyExp A u * U * energyExp A (c-u) * B)
  have hd : Differentiable ℂ f := by
    unfold f
    simp_rw [two_expand F]
    fun_prop
  let g (x : ℝ) := ∑ i, ∑ j, Real.exp (x * F.E i) * ‖F.entry U i j‖ *
    Real.exp ((c.re-x) * F.E j) * ‖F.entry B j i‖
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := c.re) (b := (0 : ℝ))).exists_bound_of_continuousOn
    (f := g) (by unfold g; fun_prop)
  apply PhragmenLindelof.vertical_strip (f := f) (hd.diffContOnCl) _ a b hl hr
  refine ⟨0,div_pos Real.pi_pos (sub_pos.mpr he),0,Asymptotics.IsBigO.of_bound K ?_⟩
  refine Filter.Eventually.filter_mono inf_le_right (eventually_principal.mpr ?_)
  intro u hu
  change u.re ∈ Ioo c.re 0 at hu
  simp only [zero_mul,Real.exp_zero,norm_one,mul_one]
  apply le_trans _ (hK u.re (Ioo_subset_Icc_self hu))
  unfold f g
  rw [two_expand F,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  simp [Complex.norm_exp]

-- REPORTS
end SK
end
end
#check SK.energy_join
#print axioms SK.energy_join
#check SK.col_bound
#print axioms SK.col_bound
#check SK.iso_mul
#print axioms SK.iso_mul
#check SK.phase_iso
#print axioms SK.phase_iso
#check SK.one_hot
#print axioms SK.one_hot
#check SK.two_expand
#print axioms SK.two_expand
#check SK.strip_pair
#print axioms SK.strip_pair
