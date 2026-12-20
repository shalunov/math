module
public import SKLogPressure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem log_convex_mark (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) (g : Sample n) (K J : Kern)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (e : s+t = 1) :
    Real.log (volumeZ Γ β l a (s • K + t • J) g) ≤
      s * Real.log (volumeZ Γ β l a K g) + t * Real.log (volumeZ Γ β l a J g) := by
  let Z := fun x => volumeZ Γ β l a x g
  let w := fun x => pathWeight β l a x g
  let M := s * Real.log (Z K) + t * Real.log (Z J)
  have b (x) (p : History n) :
      Real.exp (l * Gaction β g p + n * markTerm β a x p - Real.log (Z x)) = w x p / Z x := by
    rw [Real.exp_sub,Real.exp_log (volume_pos hg hb ..)];rfl
  have u (p : History n) :
      w (s • K + t • J) p / Real.exp M ≤ s * (w K p/Z K) + t * (w J p/Z J) := by
    rw [← b,← b]
    have d := convexOn_exp.2 (Set.mem_univ (l * Gaction β g p + n * markTerm β a K p - Real.log (Z K)))
      (Set.mem_univ (l * Gaction β g p + n * markTerm β a J p - Real.log (Z J))) hs ht e
    simp only [smul_eq_mul] at d
    refine le_trans (le_of_eq ?_) d
    unfold w pathWeight M markTerm
    rw [← Real.exp_sub,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    congr 1
    linear_combination -(l*Gaction β g p + n*a*‖Qblock β p‖^2) * e
  have d := integral_mono ((weight_int hg hb l a (s • K + t • J) g).div_const (Real.exp M))
    ((((weight_int hg hb l a K g).div_const (Z K)).const_mul s).add
      (((weight_int hg hb l a J g).div_const (Z J)).const_mul t)) u
  simp only [Pi.add_apply] at d
  rw [integral_div,integral_add (((weight_int hg hb l a K g).div_const _).const_mul s)
    (((weight_int hg hb l a J g).div_const _).const_mul t),
    integral_const_mul,integral_const_mul,integral_div,integral_div] at d
  change Z (s • K + t • J) / Real.exp M ≤ s*(Z K/Z K) + t*(Z J/Z J) at d
  rw [div_self (volume_pos hg hb l a K g).ne',div_self (volume_pos hg hb l a J g).ne',
    mul_one,mul_one,e,div_le_one (Real.exp_pos _)] at d
  exact (Real.log_le_iff_le_exp (volume_pos hg hb ..)).mpr d

theorem quenched_convex (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) (l a : ℝ) :
    ConvexOn ℝ Set.univ (quenched n Γ β l a) := by
  refine ⟨convex_univ,?_⟩
  intro K _ J _ s t hs ht e
  simp only [quenched,smul_eq_mul]
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((pressure_int hg hb ..).const_mul _) ((pressure_int hg hb ..).const_mul _)]
  apply integral_mono (pressure_int hg hb ..)
    (((pressure_int hg hb ..).const_mul _).add ((pressure_int hg hb ..).const_mul _))
  intro g
  simp only [samplePressure,Pi.add_apply,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (log_convex_mark hg hb _ _ _ _ _ hs ht e) (Nat.cast_nonneg _)

-- REPORTS
end SK
end
end
#check SK.log_convex_mark
#print axioms SK.log_convex_mark
#check SK.quenched_convex
#print axioms SK.quenched_convex
