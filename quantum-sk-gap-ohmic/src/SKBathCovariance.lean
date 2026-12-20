module
public import SKAddedRow

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}

def livePart (β : ℝ) (i : Bond n) (z : Duo n 1) := cavityAmp n * siteLoad β i z.1
def missingPart (β : ℝ) (i : Bond n) (z : Duo n 1) :=
  (Real.sqrt ((n:ℝ)+1))⁻¹ * siteLoad β i z.1
def scalarLoad (β : ℝ) (n : ℕ) := β / Real.sqrt (2*((n:ℝ)+1))

theorem scalar_load_sq (β : ℝ) (n : ℕ) :
    scalarLoad β n ^ 2 = β^2 / (2*((n:ℝ)+1)) := by
  rw [scalarLoad,div_pow,Real.sq_sqrt (by positivity)]

theorem live_dot (hn : 0 < n) (β : ℝ) (p q : Duo n 1) :
    ∑ i, livePart β i p * livePart β i q =
      cavityAmp n^2 * (n * (β^2/2) * ‖Rblock β p.1 q.1‖^2) := by
  simp only [livePart,siteLoad,mul_mul_mul_comm (cavityAmp n) _ (cavityAmp n),
    ← Finset.mul_sum,clockCoeff_product hn,sq (cavityAmp n)]

theorem missing_dot (hn : 0 < n) (β : ℝ) (p q : Duo n 1) :
    ∑ i, missingPart β i p * missingPart β i q =
      cavityAmp n^2 * (β^2/2) * ‖Rblock β p.1 q.1‖^2 := by
  let r := (Real.sqrt ((n:ℝ)+1))⁻¹
  simp only [missingPart,mul_mul_mul_comm (Real.sqrt ((n:ℝ)+1))⁻¹ _ (Real.sqrt ((n:ℝ)+1))⁻¹,← Finset.mul_sum,siteLoad,clockCoeff_product hn]
  change r*r*_ = _
  unfold r
  rw [← sq,inv_pow,Real.sq_sqrt (by positivity),cavity_amp_sq]
  ring

theorem smaller_cov (hn : 0 < n) (β : ℝ) (p q : Duo n 1) :
    ∑ i, Sum.elim (livePart β) (missingPart β) i p * Sum.elim (livePart β) (missingPart β) i q =
      ∑ i, siteLoad β i p.1 * siteLoad β i q.1 := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,live_dot hn,missing_dot hn,siteLoad,
    clockCoeff_product hn,cavity_amp_sq]
  field_simp

theorem enlarged_cov (hb : 0 ≤ β) (hn : 0 < n) (p q : Duo n 1) :
    (∑ i, Sum.elim (livePart β) (rowLoad β) i p * Sum.elim (livePart β) (rowLoad β) i q) +
      scalarLoad β n ^ 2 = ∑ i, together β p i * together β q i := by
  rw [Fintype.sum_sum_type,joint_cov hb hn one_pos]
  simp only [Sum.elim_inl,Sum.elim_inr,live_dot hn,row_cov hn,cavity_amp_sq,scalar_load_sq,
    blend,Nat.cast_one,one_smul,norm_smul,Real.norm_eq_abs,sq_abs,mul_pow,norm_add_sq_real,
    real_inner_smul_left,solo_norm]
  field_simp

-- REPORTS
end SK
end
end
#check SK.scalar_load_sq
#print axioms SK.scalar_load_sq
#check SK.live_dot
#print axioms SK.live_dot
#check SK.missing_dot
#print axioms SK.missing_dot
#check SK.smaller_cov
#print axioms SK.smaller_cov
#check SK.enlarged_cov
#print axioms SK.enlarged_cov
