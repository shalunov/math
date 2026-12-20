module

public import SKFockCanonicalRemoval
public import SKFockSpinWard

@[expose] public section

namespace SKFock

open Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

theorem bareAxis_globalBound (x w : ℝ) (hx : 0 < x) :
    ‖bareKernel x w‖ ≤ 1+1/x := by
  have hD : 0 < w^2+x := by positivity
  have hQ : 2*|w| ≤ w^2+1 := by nlinarith [sq_nonneg (|w|-1), sq_abs w]
  rw [bareKernel, Real.norm_eq_abs, abs_div, abs_of_pos hD, abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (div_le_iff₀ hD).mpr
  have hh : (1+1/x)*(w^2+x) = w^2+1+(x+w^2/x) := by field_simp; ring
  rw [hh]
  linarith [show 0 ≤ x+w^2/x by positivity]

noncomputable def bareAxisBCF (x : ℝ) (hx : 0 < x) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨bareKernel x, by
    unfold bareKernel
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro w
    exact (show 0 < w^2+x by positivity).ne'⟩ (2*(1+1/x)) (fun w t => by
      change dist (bareKernel x w) (bareKernel x t) ≤ _
      rw [dist_eq_norm]
      linarith [norm_sub_le (bareKernel x w) (bareKernel x t), bareAxis_globalBound x w hx,
        bareAxis_globalBound x t hx])

noncomputable def CutoffGround.spinMass {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround μ Γ n) (i : b.I) : ℝ :=
  (fockEntry (cutoffGrid n) (cutoffGrid_pos n) b.basis b.vec none b.i₀ i)^2

theorem CutoffGround.spinMass_summable {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround μ Γ n) : Summable b.spinMass := by
  let z := spinZ (b.vec b.i₀ : Fock (CutoffModes n))
  have h := (square_summable_iff (b.basis.repr z)).2 (lp.memℓp (b.basis.repr z))
  exact h.congr fun i => by
    rw [b.basis.repr_apply_apply]
    rfl

theorem exact_cutoff_ground_nonempty (μ : Measure ℝ) (Γ : ℝ) (n : ℕ) :
    Nonempty (CutoffGround μ Γ n) := by
  obtain ⟨I, _, b, ell, u, i₀, _, hu, he, hmin, _, _⟩ :=
    original_countable_ground_frame (cutoffGrid n) (cutoffGrid_pos n) Γ (oscillatorCoupling μ n)
  exact ⟨⟨I,b,ell,u,hu,he,i₀,hmin⟩⟩

theorem CutoffGround.spinMass_unity {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround μ Γ n) : (∑' i, b.spinMass i) = 1 := by
  let z := spinZ (b.vec b.i₀ : Fock (CutoffModes n))
  have ht := b.basis.tsum_inner_mul_inner z z
  have he (i : b.I) : inner ℝ z (b.basis i) * inner ℝ (b.basis i) z = b.spinMass i := by
    calc
      _ = inner ℝ (b.basis i) z * inner ℝ (b.basis i) z :=
        congrArg (fun a : ℝ => a * inner ℝ (b.basis i) z) (real_inner_comm z (b.basis i)).symm
      _ = (inner ℝ (b.basis i) z)^2 := (pow_two _).symm
      _ = _ := rfl
  simp_rw [he] at ht
  calc
    _ = ‖z‖^2 := ht.trans (real_inner_self_eq_norm_sq z)
    _ = ‖(b.vec b.i₀ : Fock (CutoffModes n))‖^2 := by
      simp only [norm_sq_occupation, z, spinZ_at, mul_pow, spinSign_sq, one_mul]
    _ = 1 := by rw [b.vec_exact b.i₀, b.basis.orthonormal.1 b.i₀, one_pow]

/-- Actual normalized spin spectral law of the chosen exact finite ground
eigenvector, retaining any zero-energy matrix elements. At x>0 the
observation kernel has value zero at the origin. -/
noncomputable def CutoffGround.spinLaw {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround μ Γ n) : FiniteMeasure ℝ :=
  ⟨SKJointKMS.atoms b.spinMass (fun i => b.energy i-b.energy b.i₀),
    SKJointKMS.atoms_isFinite _ _ (fun _ => sq_nonneg _) b.spinMass_summable⟩

theorem CutoffGround.spinLaw_probability {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround μ Γ n) : IsProbabilityMeasure (b.spinLaw : Measure ℝ) := by
  constructor
  change SKJointKMS.atoms b.spinMass _ Set.univ = 1
  have hnn (i : b.I) : 0 ≤ b.spinMass i := sq_nonneg _
  rw [SKJointKMS.atoms_univ b.spinMass (fun i => b.energy i-b.energy b.i₀) hnn b.spinMass_summable,
    b.spinMass_unity, ENNReal.ofReal_one]

theorem CutoffGround.axis_eq_spinLaw {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround μ Γ n) (x : ℝ) (hx : 0 < x) :
    (∫ w, bareKernel x w ∂(b.spinLaw : Measure ℝ)) = b.axis x := by
  have : Countable b.I := occupation_hilbert_basis_countable b.basis
  have hs : Summable (fun i : b.I => b.spinMass i *
      ‖bareKernel x (b.energy i-b.energy b.i₀)‖) :=
    (b.spinMass_summable.mul_right (1+1/x)).of_nonneg_of_le
      (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (fun _ => mul_le_mul_of_nonneg_left (bareAxis_globalBound x _ hx) (sq_nonneg _))
  change (∫ w, bareKernel x w ∂SKJointKMS.atoms b.spinMass (fun i => b.energy i-b.energy b.i₀)) = _
  rw [SKJointKMS.atoms_integral b.spinMass _ (fun _ => sq_nonneg _) hs]
  apply tsum_congr
  intro i
  unfold CutoffGround.spinMass bareKernel
  ring

/-- A weak limit of the literal original finite Fock spin laws is sufficient
for canonical passive removal. No low/high moment or static matching
assumption is imposed on the spin-law convergence. -/
theorem original_canonical_removal_of_spin_weak_limit (μ : FiniteMeasure ℝ)
    (hpos : ∀ᵐ w ∂(μ : Measure ℝ), 0 < w) (hχ : Integrable (fun w => 2/w) (μ : Measure ℝ))
    (hχpos : 0 < ∫ w, 2/w ∂(μ : Measure ℝ)) (Γ : ℝ)
    (b : ∀ n, CutoffGround (μ : Measure ℝ) Γ n)
    (hWeak : Tendsto (fun n => (b n).spinLaw) atTop (𝓝 μ)) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
      Transfer.Removal (fun _ : Unit => Passive.line (μ : Measure ℝ))
        (Passive.line (μ : Measure ℝ)) (fun _ => σ) := by
  apply original_canonical_removal_of_positive_axis_match (μ : Measure ℝ) hpos hχ hχpos Γ b
  intro x hx
  exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) (bareAxisBCF x hx)).congr
    (fun n => (b n).axis_eq_spinLaw x hx)

end SKFock

#print axioms SKFock.exact_cutoff_ground_nonempty
#print axioms SKFock.CutoffGround.spinLaw_probability
#print axioms SKFock.CutoffGround.axis_eq_spinLaw
#print axioms SKFock.original_canonical_removal_of_spin_weak_limit
