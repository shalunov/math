module
public import SKSignedProbe

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

open Matrix

def film (v : Cube n) (p : History n) (t : ℝ) := fieldSum v (spinPath p t)

theorem film_trace (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ)
    {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (he : b ≤ β) :
    (∫ p, ((film v p a * film v p b : ℝ) : ℂ) ∂gibbsLoops d Γ β) =
      Micro.corr (basis d Γ) β (D (fieldSum v)) ↑(b-a) := by
  let f := fun x => (fieldSum v x : ℂ)
  have h := ordered_trace d hg (ha.trans (ab.trans he))
    (m := [(a,f),(b,f)]) ⟨ha,ab,he⟩
  simp only [observe,markedM,show diagonal f = D (fieldSum v) from rfl,mul_one,← mul_assoc] at h
  simp only [film,Complex.ofReal_mul]
  unfold f at h
  rw [h,trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  have eq : propM d Γ b β * propM d Γ 0 a = propM d Γ (b-a) β := by
    rw [show propM d Γ 0 a = propM d Γ β (β+a) by
      unfold propM;rw [show β-(β+a)=0-a by ring],propM_join]
    unfold propM
    rw [show b-(β+a)=b-a-β by ring]
  rw [eq,propM_energy,propM_energy,Micro.corr,gibbs_formula,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Z_trace (basis d Γ),div_eq_inv_mul]
  have e (u v : ℂ) : energyExp (ham d Γ) u * energyExp (ham d Γ) v =
      energyExp (ham d Γ) (u+v) := by
    unfold energyExp
    rw [add_smul]
    exact (NormedSpace.exp_add_of_commute
      (((Commute.refl _).smul_left u).smul_right v)).symm
  rw [e,Complex.ofReal_sub,neg_sub,neg_add_eq_sub]

def probeCorr (d : Cube n → ℝ) (v : Cube n) (Γ β t : ℝ) :=
  let F := basis d Γ
  ∑ k, wt F (pop F β) (D (fieldSum v)) k * SK.thermal β t |gap F k|

theorem film_formula (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ)
    {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (he : b ≤ β) :
    (∫ p, film v p a * film v p b ∂gibbsLoops d Γ β) = probeCorr d v Γ β (b-a) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,film_trace d v hg ha ab he,
    folded_expansion _ _ _ (field_star v)]
  simp only [probeCorr,Complex.ofReal_sum,Complex.ofReal_mul,thermal_kms]

theorem probe_deficit (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ) (hb : 0 < β)
    {t : ℝ} (ht : t ∈ Icc 0 β) :
    probeCorr d v Γ β 0 - probeCorr d v Γ β t ≤ t*(β-t)/β * (2*Γ*n) := by
  let F := basis d Γ
  have a := mul_le_mul_of_nonneg_left (probe_first d v hg β)
    (div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hb.le)
  refine le_trans ?_ a
  unfold probeCorr
  dsimp only
  rw [← sum_sub_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  have z : SK.thermal β 0 |gap F k| = 1 := by
    simp only [SK.thermal,neg_zero,zero_mul,Real.exp_zero,sub_zero]
    exact div_self (by positivity)
  have b := mul_le_mul_of_nonneg_left (folded_deficit hb (abs_nonneg (gap F k)) ht)
    (wt_nonneg F (pop_nn F β) (D (fieldSum v)) k)
  dsimp [F] at z b
  rw [z]
  linarith only [b]

-- REPORTS
end SK
end
end
#check SK.film_trace
#print axioms SK.film_trace
#check SK.film_formula
#print axioms SK.film_formula
#check SK.probe_deficit
#print axioms SK.probe_deficit
