module
public import SKLagSquare

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

def gibbsSpectrum (hn : 0 < n) (d : Cube n → ℝ) (Γ β : ℝ) : SpectrumP :=
  ⟨folded d Γ β Z,by
    let : NeZero n := ⟨hn.ne'⟩
    exact (probabilities _ _ _ _).1⟩

def bondSpectrum (hn : 0 < n) (Γ β : ℝ) (J : Bonds n) :=
  gibbsSpectrum hn (potential J) Γ β

def orderedSpectrum (hn : 0 < n) (Γ β : ℝ) (g : Sample n) :=
  gibbsSpectrum hn (energy g) Γ β

theorem original_spectrum (hn : 0 < n) (Γ β : ℝ) (g : Sample n) :
    orderedSpectrum hn Γ β g = bondSpectrum hn Γ β (fun p => coupling p g) :=
  ProbabilityMeasure.toMeasure_injective (same_spectrum hn g Γ β)

theorem spectrum_support (hn : 0 < n) (d : Cube n → ℝ) (Γ β : ℝ) :
    NonnegFreq (gibbsSpectrum hn d Γ β) := by
  change ∀ᵐ x ∂folded d Γ β Z, 0 ≤ x
  rw [fold_map]
  exact (ae_map_iff (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.aemeasurable measurableSet_Ici).mpr
    (Eventually.of_forall fun x => abs_nonneg x)

theorem spectrum_kms (hn : 0 < n) (d : Cube n → ℝ) (Γ β t : ℝ) :
    (thermalLag β (gibbsSpectrum hn d Γ β) t : ℂ) = Micro.C d Γ β t := by
  rw [thermalLag,site_kms,← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall (thermal_kms β t))

theorem pair_insert (d : Cube n → ℝ) (hg : 0 ≤ Γ) (ht : t ∈ Icc 0 β) (i : Fin n) :
    (∫ p, ((spin p i 0 * spin p i t : ℝ) : ℂ) ∂gibbsLoops d Γ β) =
      Micro.corr (basis d Γ) β (Z i) t := by
  have a := ordered_trace d hg (ht.1.trans ht.2)
    (m := [(0,Micro.sign i),(t,Micro.sign i)]) ⟨le_rfl,ht.1,ht.2⟩
  simp only [observe,markedM,show Matrix.diagonal (Micro.sign i) = Z i from rfl,
    mul_one,← mul_assoc] at a
  simp only [spin,Complex.ofReal_mul,sign_eq]
  rw [a,Matrix.trace_mul_comm]
  simp only [propM_energy,sub_zero,neg_zero,Complex.ofReal_zero,
    show energyExp (ham d Γ) 0 = 1 by simp [energyExp],mul_one,← Matrix.mul_assoc]
  rw [Micro.corr,gibbs_formula,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.trace_smul,smul_eq_mul,Z_trace (basis d Γ),div_eq_inv_mul]
  have e (u v : ℂ) : energyExp (ham d Γ) u * energyExp (ham d Γ) v =
      energyExp (ham d Γ) (u+v) := by
    unfold energyExp
    rw [add_smul]
    exact (NormedSpace.exp_add_of_commute
      (((Commute.refl _).smul_left u).smul_right v)).symm
  rw [e,Complex.ofReal_sub,neg_sub,neg_add_eq_sub]

theorem actual_path_lag (hn : 0 < n) (d : Cube n → ℝ) (hg : 0 ≤ Γ) (ht : t ∈ Icc 0 β) :
    thermalLag β (gibbsSpectrum hn d Γ β) t =
      ∫ p, Q p 0 t ∂gibbsLoops d Γ β := by
  have := gibbs_probability d hg (ht.1.trans ht.2)
  have h (i : Fin n) : Integrable (fun p => spin p i 0 * spin p i t) (gibbsLoops d Γ β) :=
    (integrable_const (1:ℝ)).mono' ((spin_m i _).mul (spin_m i _)).aestronglyMeasurable
      (Eventually.of_forall fun p => by simp [Real.norm_eq_abs,abs_spin])
  apply Complex.ofReal_injective
  rw [spectrum_kms,Micro.C]
  change _ = ((∫ p, (∑ i, spin p i 0 * spin p i t) / n ∂gibbsLoops d Γ β : ℝ) : ℂ)
  rw [integral_div,integral_finsetSum _ (fun i _ => h i),Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp_rw [← integral_complex_ofReal,pair_insert d hg ht]

-- REPORTS
end SK
end
end
#check SK.original_spectrum
#print axioms SK.original_spectrum
#check SK.spectrum_support
#print axioms SK.spectrum_support
#check SK.spectrum_kms
#print axioms SK.spectrum_kms
#check SK.pair_insert
#print axioms SK.pair_insert
#check SK.actual_path_lag
#print axioms SK.actual_path_lag
