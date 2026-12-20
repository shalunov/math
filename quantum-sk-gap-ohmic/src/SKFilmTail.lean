module
public import SKGaugeLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

open Matrix
theorem film_tilt_trace (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ) (θ : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (he : b ≤ β) :
    (∫ p, Real.exp (θ*(film v p a-film v p b)) ∂gibbsLoops d Γ β) =
      realTr (propM d Γ (b-a) β * gauge v θ * propM d Γ 0 (b-a) * gauge v (-θ)) /
        partition (basis d Γ) β := by
  let f := fun (h : ℝ) (x : Cube n) => (Real.exp (h*fieldSum v x) : ℂ)
  have h := ordered_trace d hg (ha.trans (ab.trans he))
    (m := [(a,f θ),(b,f (-θ))]) ⟨ha,ab,he⟩
  simp only [observe,markedM,show ∀ r, diagonal (f r) = gauge v r from fun _ => rfl,
    mul_one,← mul_assoc] at h
  rw [trace_mul_comm] at h
  simp only [← Matrix.mul_assoc] at h
  have eq : propM d Γ b β * propM d Γ 0 a = propM d Γ (b-a) β := by
    rw [show propM d Γ 0 a = propM d Γ β (β+a) by
      unfold propM;rw [show β-(β+a)=0-a by ring],propM_join]
    unfold propM
    rw [show b-(β+a)=b-a-β by ring]
  rw [eq,show propM d Γ a b = propM d Γ 0 (b-a) by simp [propM]] at h
  have j (p : History n) : f θ (spinPath p a) * f (-θ) (spinPath p b) =
      (Real.exp (θ*(film v p a-film v p b)) : ℂ) := by
    unfold f film
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_mul,← sub_eq_add_neg,← mul_sub]
  simp_rw [j] at h
  rw [integral_complex_ofReal] at h
  simpa only [realTr,Complex.ofReal_re,Complex.div_ofReal_re] using congrArg Complex.re h

def tiltBill (n : ℕ) (Γ β θ : ℝ) := Real.exp (β*Γ*n*(Real.cosh θ-1))

theorem tilt_sorted (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ) (hb : 0 < β) (θ : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (he : b ≤ β) :
    (∫ p, Real.exp (θ*(film v p a-film v p b)) ∂gibbsLoops d Γ β) ≤ tiltBill n Γ β θ := by
  have l := gauge_limit v d Γ (-θ/2) hb (t:=b-a) ⟨sub_nonneg.mpr ab,by linarith⟩
  rw [show 2*(-θ/2) = -θ by ring,neg_neg,Real.cosh_neg] at l
  rw [film_tilt_trace d v hg θ ha ab he,div_le_iff₀ (partition_pos _ _)]
  refine l.trans ((variation d (le_mul_of_one_le_right hg (Real.one_le_cosh θ)) hb.le).trans_eq ?_)
  unfold tiltBill
  ring_nf

theorem film_mgf (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ) (hb : 0 < β) (θ : ℝ)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 β) (he : b ∈ Set.Icc 0 β) :
    (∫ p, Real.exp (θ*(film v p a-film v p b)) ∂gibbsLoops d Γ β) ≤ tiltBill n Γ β θ := by
  rcases le_total a b with h|h
  · exact tilt_sorted d v hg hb θ ha.1 h he.2
  simpa only [show ∀ p, -θ * (film v p b-film v p a) = θ * (film v p a-film v p b) from fun p => by ring,tiltBill,Real.cosh_neg] using
    tilt_sorted d v hg hb (-θ) he.1 h ha.2

-- REPORTS
end SK
end
end
#check SK.film_tilt_trace
#print axioms SK.film_tilt_trace
#check SK.tilt_sorted
#print axioms SK.tilt_sorted
#check SK.film_mgf
#print axioms SK.film_mgf
