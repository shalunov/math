module
public import MarkedRows
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral


/-! Root -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

open Matrix
open scoped MatrixOrder
variable {n : ℕ} {δ : ℝ} {K : ℝ → ℝ}

theorem kernel_even (sk : Spectral K) (a b : ℝ) : K (a-b) = K (b-a) := by
  obtain ⟨μ,_,_,rfl⟩ := sk
  unfold line
  rw [abs_sub_comm]

theorem kernel_psd (x : Field n) (d : 0 < δ) (sk : Spectral K) :
    (bathMatrix x δ K).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [transpose_apply,bathMatrix,of_apply,kernel_even sk (x j) (x i)]
  · intro v
    rw [star_trivial]
    exact bath_pos x v d.le sk

def root (x : Field n) (δ : ℝ) (K : ℝ → ℝ) : Sq n := CFC.sqrt (bathMatrix x δ K)

theorem factor (x : Field n) (d : 0 < δ) (sk : Spectral K) :
    root x δ K * (root x δ K)ᵀ = bathMatrix x δ K := by
  have t : (root x δ K).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  rw [← conjTranspose_eq_transpose_of_trivial,t.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (kernel_psd x d sk).nonneg

end Marked
end
end

/-! WhiteGaussian -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

open Finset
def gauss (x : ℝ) := Real.exp (-(1/2:ℝ)*x^2) / Real.sqrt (Real.pi/(1/2))

theorem gauss_mgf (z : ℝ) :
    Integrable (fun x => gauss x * Real.exp (z*x)) ∧
    (∫ x, gauss x * Real.exp (z*x)) = Real.exp (z^2/2) := by
  have h : (fun x => gauss x * Real.exp (z*x)) =
      fun x => Real.exp (-(1/2:ℝ)*(x-z)^2) * (Real.exp (z^2/2) / Real.sqrt (Real.pi/(1/2))) := by
    funext x
    rw [gauss,div_mul_eq_mul_div,← Real.exp_add,← mul_div_assoc,← Real.exp_add]
    ring_nf
  rw [h]
  refine ⟨((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).comp_sub_right z).mul_const _,?_⟩
  rw [integral_mul_const,integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(1/2:ℝ)*t^2)),
    integral_gaussian,mul_div_cancel₀ _ (by positivity)]

variable {n : ℕ}
def white (u : Field n) := ∏ i, gauss (u i)
theorem white_pos (u : Field n) : 0 < white u := prod_pos fun _ _ => by unfold gauss; positivity

theorem white_mgf (z : Field n) :
    Integrable (fun u : Field n => white u * Real.exp (∑ i, z i * u i)) ∧
    (∫ u : Field n, white u * Real.exp (∑ i, z i * u i)) = Real.exp (∑ i, z i^2/2) := by
  simp_rw [white,Real.exp_sum,← prod_mul_distrib]
  refine ⟨Integrable.fintype_prod (μ:=fun _ => volume)
    (f:=fun i (t : ℝ) => gauss t * Real.exp (z i * t)) (fun i => (gauss_mgf (z i)).1),?_⟩
  rw [integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) => gauss t * Real.exp (z i*t))]
  exact prod_congr rfl fun i _ => (gauss_mgf _).2

end Marked
end
end

/-! Hubbard -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ} {Γ δ : ℝ} {K : ℝ → ℝ} {x : Field n}

def joint (Γ δ h : ℝ) (W : Sq n) (a : Spins n) (u : Field n) :=
  white u * chain (rho Γ δ) (fields δ h (fieldOf W u)) a
def partition (Γ δ h : ℝ) (K : ℝ → ℝ) (x : Field n) := ∑ a, weight Γ δ h K x a

theorem partition_pos (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (K : ℝ → ℝ) (x : Field n) :
    0 < partition Γ δ h K x := sum_pos (fun _ _ => weight_pos a d h K x _) univ_nonempty

theorem joint_pos (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (W : Sq n) (b : Spins n) (u : Field n) :
    0 < joint Γ δ h W b u :=
  mul_pos (white_pos u) (chain_pos (rho_range a d) (fun _ _ => Real.exp_pos _) _)

theorem hubbard (Γ h : ℝ) (d : 0 < δ) (W : Sq n) (f : W * Wᵀ = bathMatrix x δ K)
    (a : Spins n) : Integrable (joint Γ δ h W a) ∧
      (∫ u, joint Γ δ h W a u) = weight Γ δ h K x a := by
  have e : joint Γ δ h W a = fun u => chain (rho Γ δ) (fields δ h 0) a *
      (white u * Real.exp (∑ i, source W δ a i * u i)) := by
    ext u
    rw [joint,field_tilt,mul_left_comm]
  rw [e]
  refine ⟨(white_mgf (source W δ a)).1.const_mul _,?_⟩
  rw [integral_const_mul,(white_mgf (source W δ a)).2,bath_tilt Γ h d x K W f]

def density (Γ δ h : ℝ) (K : ℝ → ℝ) (x : Field n) (u : Field n) :=
  (∑ a, joint Γ δ h (root x δ K) a u) / partition Γ δ h K x

def noiseLaw (Γ δ h : ℝ) (K : ℝ → ℝ) (x : Field n) : Measure (Field n) :=
  volume.withDensity fun u => ENNReal.ofReal (density Γ δ h K x u)

theorem density_meas (Γ δ h : ℝ) (K : ℝ → ℝ) (x : Field n) :
    Measurable (density Γ δ h K x) := by
  have m := field_meas (root x δ K)
  unfold density joint white gauss chain fields
  fun_prop

theorem density_pos (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (K : ℝ → ℝ) (x : Field n) (u : Field n) :
    0 < density Γ δ h K x u :=
  div_pos (sum_pos (fun _ _ => joint_pos a d h _ _ u) univ_nonempty)
    (partition_pos a d h K x)

theorem density_total (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (sk : Spectral K) (x : Field n) :
    Integrable (density Γ δ h K x) ∧ (∫ u, density Γ δ h K x u) = 1 := by
  have u := hubbard Γ h d _ (factor x d sk)
  unfold density
  refine ⟨(integrable_finsetSum _ (fun b _ => (u b).1)).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (fun b _ => (u b).1)]
  simp_rw [fun b => (u b).2]
  exact div_self (partition_pos a d h K x).ne'

theorem posterior_probability (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (sk : Spectral K) (x : Field n) :
    IsProbabilityMeasure (noiseLaw Γ δ h K x) := by
  obtain ⟨i,t⟩ := density_total a d h sk x
  constructor
  rw [noiseLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun u => (density_pos a d h K x u).le),
    t,ENNReal.ofReal_one]

end Marked
end
end

/-! Posterior -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ} {Γ δ : ℝ} {K : ℝ → ℝ} {x : Field n}

def condLaw (Γ δ h : ℝ) (K : ℝ → ℝ) (x u : Field n) :=
  law Γ δ h (fieldOf (root x δ K) u)

theorem condition (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (K : ℝ → ℝ) (x u : Field n) (b : Spins n) :
    density Γ δ h K x u * condLaw Γ δ h K x u b =
      joint Γ δ h (root x δ K) b u / partition Γ δ h K x := by
  have l : 0 < ∑ c, chain (rho Γ δ) (fields δ h (fieldOf (root x δ K) u)) c :=
    sum_pos (fun _ _ => chain_pos (rho_range a d) (fun _ _ => Real.exp_pos _) _) univ_nonempty
  simp only [condLaw,law,prob,density,joint,← mul_sum]
  rw [div_mul_eq_mul_div,mul_assoc,mul_div_cancel₀ _ l.ne']

theorem marginal_spin (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (sk : Spectral K)
    (x : Field n) (b : Spins n) :
    Integrable (fun u => condLaw Γ δ h K x u b) (noiseLaw Γ δ h K x) ∧
      (∫ u, condLaw Γ δ h K x u b ∂noiseLaw Γ δ h K x) = gibbs Γ δ h K x b := by
  have m := density_meas Γ δ h K x
  have p (u : Field n) := (density_pos a d h K x u).le
  have z := hubbard Γ h d _ (factor x d sk) b
  constructor
  · rw [noiseLaw]
    have l := integrable_withDensity_iff_integrable_coe_smul₀
      (g:=fun u => condLaw Γ δ h K x u b) (μ:=(volume : Measure (Field n)))
      m.real_toNNReal.aemeasurable
    simp only [Real.coe_toNNReal _ (p _),ENNReal.coe_nnreal_eq,
      smul_eq_mul,condition a d] at l
    exact l.mpr (z.1.div_const _)
  · rw [noiseLaw,integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (p _),smul_eq_mul,condition a d,integral_div,z.2]
    rfl

theorem cond_prob (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (K : ℝ → ℝ) (x u : Field n) :
    ∑ b, condLaw Γ δ h K x u b = 1 :=
  (chain_prob (rho_range a d) (v:=fields δ h (fieldOf (root x δ K) u))
    (fun _ _ => Real.exp_pos _)).2

def centeredForce (Γ δ h : ℝ) (K : ℝ → ℝ) (x : Field n) (i : Fin (n+1)) (u : Field n) :=
  Real.sqrt δ * (mean (condLaw Γ δ h K x u) i - mean (gibbs Γ δ h K x) i)

theorem force_zero (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (sk : Spectral K)
    (x : Field n) (i : Fin (n+1)) :
    (∫ u, centeredForce Γ δ h K x i u ∂noiseLaw Γ δ h K x) = 0 := by
  have := posterior_probability a d h sk x
  have z := marginal_spin a d h sk x
  have t := mix_test (F:=condLaw Γ δ h K x) (fun b => (z b).1) (fun b => (z b).2)
    (fun b => spin b i)
  unfold centeredForce mean
  rw [integral_const_mul,integral_sub t.1 (integrable_const _),t.2]
  simp

theorem gibbs_decomposition (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (sk : Spectral K)
    (m : regular δ x) (i j : Fin (n+1)) :
    spinMatrix Γ δ h K x i j =
      (∫ u, δ * cov (condLaw Γ δ h K x u) i j ∂noiseLaw Γ δ h K x) +
      ∫ u, centeredForce Γ δ h K x i u * centeredForce Γ δ h K x j u
        ∂noiseLaw Γ δ h K x := by
  have := posterior_probability a d h sk x
  have z := marginal_spin a d h sk x
  have e := total_cov (cond_prob a d h K x) (fun b => (z b).1) (fun b => (z b).2)
    i j (field_cov_int _ a d m h i j _)
  have t : spinMatrix Γ δ h K x i j = δ * cov (gibbs Γ δ h K x) i j := by
    simp only [spinMatrix,gram,of_apply,cov,av,mul_sum,mul_assoc]
  rw [t,e,mul_add,integral_const_mul,← integral_const_mul]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold centeredForce
  rw [mul_mul_mul_comm,Real.mul_self_sqrt d.le]

end Marked
end
end


#check Marked.kernel_even
#print axioms Marked.kernel_even
#check Marked.kernel_psd
#print axioms Marked.kernel_psd
#check Marked.factor
#print axioms Marked.factor
#check Marked.gauss_mgf
#print axioms Marked.gauss_mgf
#check Marked.white_pos
#print axioms Marked.white_pos
#check Marked.white_mgf
#print axioms Marked.white_mgf
#check Marked.partition_pos
#print axioms Marked.partition_pos
#check Marked.joint_pos
#print axioms Marked.joint_pos
#check Marked.hubbard
#print axioms Marked.hubbard
#check Marked.density_meas
#print axioms Marked.density_meas
#check Marked.density_pos
#print axioms Marked.density_pos
#check Marked.density_total
#print axioms Marked.density_total
#check Marked.posterior_probability
#print axioms Marked.posterior_probability
#check Marked.condition
#print axioms Marked.condition
#check Marked.marginal_spin
#print axioms Marked.marginal_spin
#check Marked.cond_prob
#print axioms Marked.cond_prob
#check Marked.force_zero
#print axioms Marked.force_zero
#check Marked.gibbs_decomposition
#print axioms Marked.gibbs_decomposition
