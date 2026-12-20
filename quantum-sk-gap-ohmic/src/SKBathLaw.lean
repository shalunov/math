module
public import SKStaticExp

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

def bathLaw (Γ β l a : ℝ) (X : Kern) (g : Sample n) :=
  ENNReal.ofReal (volumeZ Γ β l a X g)⁻¹ •
    (freeLoops n Γ β).withDensity (fun p => ENNReal.ofReal (pathWeight β l a X g p))

def correctedLaw (Γ β : ℝ) (X : Kern) (g : Sample n) :=
  bathLaw Γ β 1 (-(β^2/4)) X g

theorem bath_integral (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) (X : Kern) (g : Sample n)
    (f : History n → ℝ) :
    (∫ p, f p ∂bathLaw Γ β l a X g) =
    (∫ p, pathWeight β l a X g p * f p ∂freeLoops n Γ β) / volumeZ Γ β l a X g := by
  rw [bathLaw,integral_smul_measure,integral_withDensity_eq_integral_toReal_smul
    ((Measurable.of_uncurry_left (weight_joint n β l a X) (x:=g)).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),ENNReal.toReal_ofReal
    (inv_nonneg.mpr (volume_pos hg hb ..).le),smul_eq_mul,div_eq_inv_mul]
  simp only [pathWeight,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

theorem bath_real (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) (X : Kern) (g : Sample n)
    {A : Set (History n)} (ma : MeasurableSet A) :
    (bathLaw Γ β l a X g).real A =
      (∫ p in A, pathWeight β l a X g p ∂freeLoops n Γ β) / volumeZ Γ β l a X g := by
  rw [← integral_indicator_one ma,bath_integral hg hb,← integral_indicator ma]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  by_cases e : p ∈ A <;> simp [e]

theorem bath_prob (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) (X : Kern) (g : Sample n) :
    IsProbabilityMeasure (bathLaw Γ β l a X g) := by
  have e := bath_real hg hb l a X g MeasurableSet.univ
  rw [setIntegral_univ,show (∫ p, pathWeight β l a X g p ∂freeLoops n Γ β) =
    volumeZ Γ β l a X g from rfl,div_self (volume_pos hg hb ..).ne'] at e
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp e⟩

def bathPenalty (β : ℝ) (D : Kern) (p : History n) :=
  Real.exp (-(n*(β^2/4)*‖D-Qblock β p‖^2))

def bathRatio (Γ β : ℝ) (K D : Kern) (g : Sample n) :=
  touched Γ β 1 0 (β^2/4) K D g / markedZ Γ β K g

theorem ratio_range (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) (g : Sample n) :
    0 < bathRatio Γ β K D g ∧ bathRatio Γ β K D g ≤ 1 :=
  ⟨div_pos (mul_pos (Real.exp_pos _) (volume_pos hg hb ..)) (volume_pos hg hb ..),
    (div_le_one (volume_pos hg hb ..)).mpr (continuum_lower hg hb 1 0 (by positivity) K D g)⟩

theorem ratio_expectation (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) (g : Sample n) :
    (∫ p, bathPenalty β D p ∂tiltedPathLaw Γ β K g) = bathRatio Γ β K D g := by
  change (∫ p, bathPenalty β D p ∂bathLaw Γ β 1 0 K g) = _
  rw [bath_integral hg hb]
  unfold bathPenalty
  simp_rw [← square_completion β 1 0 (β^2/4) K D g,integral_const_mul]
  rfl

theorem ratio_law (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) (g : Sample n)
    (f : History n → ℝ) :
    bathRatio Γ β K D g *
      (∫ p, f p ∂correctedLaw Γ β (shiftedMark (β^2/4) K D) g) =
    ∫ p, bathPenalty β D p * f p ∂tiltedPathLaw Γ β K g := by
  change _ = ∫ p, bathPenalty β D p * f p ∂bathLaw Γ β 1 0 K g
  rw [correctedLaw,bath_integral hg hb,bath_integral hg hb,bathRatio,touched,markedZ,zero_sub]
  unfold bathPenalty
  simp_rw [← mul_assoc,← square_completion β 1 0 (β^2/4) K D g,zero_sub,mul_assoc,integral_const_mul]
  have h := (volume_pos hg hb 1 (-(β^2/4)) (shiftedMark (β^2/4) K D) g).ne'
  field_simp

-- REPORTS
end SK
end
end
#check SK.bath_integral
#print axioms SK.bath_integral
#check SK.bath_real
#print axioms SK.bath_real
#check SK.bath_prob
#print axioms SK.bath_prob
#check SK.ratio_range
#print axioms SK.ratio_range
#check SK.ratio_expectation
#print axioms SK.ratio_expectation
#check SK.ratio_law
#print axioms SK.ratio_law
