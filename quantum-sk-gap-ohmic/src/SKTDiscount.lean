module
public import SKTPool

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def logCap (μ : Measure P) (p : ℝ) (f : P → ℝ) (B : ℝ) :=
  if p=0 then (∫ x, f x ∂μ) ≤ B else (∫ x, Real.exp (p*f x) ∂μ) ≤ Real.exp (p*B)

theorem log_const_cap (μ : Measure P) [IsProbabilityMeasure μ] (p B : ℝ) :
    logCap μ p (fun _ => B) B := by simp [logCap]

theorem log_cap_mono (h : lightLog μ f) (v : 0 ≤ p) (a : p ≤ d)
    (e : logCap μ d f B) : logCap μ p f B := by
  rcases (v.trans a).eq_or_lt with he|he
  · rwa [le_antisymm a (he.ge.trans v)]
  rw [logCap,if_neg he.ne'] at e
  unfold logCap
  split_ifs with hp
  · apply le_of_mul_le_mul_left _ he
    rw [← integral_const_mul,← Real.exp_le_exp]
    exact (exp_center_le ((light_int h).const_mul d) (h.2 d)).trans e
  let t := p/d
  have tp : 0 ≤ t := div_nonneg v he.le
  have u : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one he).mpr a)
  have b (x : ℝ) : Real.exp (p*x) ≤
      (1-t)*Real.exp 0*Real.exp (p*B) + t*Real.exp (d*x)*Real.exp (p*B-d*B) := by
    have l := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (d*x-d*B))
      u tp (sub_add_cancel 1 t)
    simp only [smul_eq_mul,mul_zero,zero_add] at l
    have j : t*(d*x-d*B) = p*x-p*B := by unfold t;field_simp
    rw [j] at l
    have z := mul_le_mul_of_nonneg_right l (Real.exp_pos (p*B)).le
    rw [← Real.exp_add,sub_add_cancel,add_mul,mul_assoc t,← Real.exp_add] at z
    rw [mul_assoc t,← Real.exp_add,show d*x+(p*B-d*B) = d*x-d*B+p*B by ring]
    exact z
  refine (integral_mono (h.2 p) ((integrable_const _).add
    (((h.2 d).const_mul t).mul_const (Real.exp (p*B-d*B)))) (fun x => b (f x))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (((h.2 d).const_mul t).mul_const _),
    integral_const,probReal_univ,one_smul,integral_mul_const,integral_const_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e tp) (Real.exp_pos _).le)).trans_eq ?_
  rw [mul_assoc t,← Real.exp_add,show d*B+(p*B-d*B)=p*B by ring,Real.exp_zero]
  ring

theorem pool_cap [NeZero b] {F : Fin b → P → ℝ}
    (m : ∀ i, lightLog μ (F i)) (h : 0 < d) (u : d ≤ 1)
    (a : ∀ i, logCap μ d (F i) B) :
    logCap μ d (fun x => logPool (fun i => F i x)) (B + Real.log b / d) := by
  have hb := Nat.pos_of_ne_zero (NeZero.ne b)
  simp only [logCap,if_neg h.ne'] at a ⊢
  have t (i : Fin b) := (m i).2 d
  refine (integral_mono ((light_pool m).2 d) (integrable_finsetSum _ (fun i _ => t i))
    (fun x => pool_frac (fun i => F i x) h u)).trans ?_
  rw [integral_finsetSum _ (fun i _ => t i),mul_add,mul_div_cancel₀ _ h.ne',Real.exp_add,
    Real.exp_log (by positivity : (0:ℝ) < b)]
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => a i)

-- REPORTS
end SK
end
end
#check SK.log_const_cap
#print axioms SK.log_const_cap
#check SK.log_cap_mono
#print axioms SK.log_cap_mono
#check SK.pool_cap
#print axioms SK.pool_cap
