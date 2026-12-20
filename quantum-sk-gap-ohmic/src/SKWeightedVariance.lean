module
public import SKWeightedExchange

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {ι : Type} [Fintype ι] {S : Finset ι} {e : ι} {f : (ι → ℝ) → ℝ} {L : ι → ℝ}

theorem wcltwo (p : ι) : MemLp (fun g : ι → ℝ => g p) 2 (white ι) := by
  have h : MemLp id 2 (gaussianReal 0 1) := by simpa using
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  exact h.comp_measurePreserving (measurePreserving_eval _ p)

def wcEdgeBound (f : (ι → ℝ) → ℝ) (L : ι → ℝ) :=
  ∀ (x y : (ι → ℝ)) (e : ι), (∀ i, i ≠ e → x i = y i) →
    |f x - f y| ≤ L e * |x e - y e|

theorem wctwins_second (e : ι) :
    Integrable (fun x : wcTwins ι => x.1 e ^ 2 + x.2 e ^ 2) (wctwins ι) ∧
    (∫ x, x.1 e ^ 2 + x.2 e ^ 2 ∂wctwins ι) = 2 := by
  have i : Integrable (fun g => g e ^ 2) (white ι) :=
    (memLp_two_iff_integrable_sq (wcltwo e).aestronglyMeasurable).mp (wcltwo e)
  have a : (∫ g, g e ^ 2 ∂white ι) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simp only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] at h
    have u : (white ι).map (fun g => g e) = gaussianReal 0 1 := (measurePreserving_eval _ e).map_eq
    rw [← u, integral_map (φ := fun g : ι → ℝ => g e) (μ := white ι) (f := fun x : ℝ => x^2)
      (measurable_pi_apply e).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable] at h
    exact h
  refine ⟨(i.comp_fst _).add (i.comp_snd _),?_⟩
  rw [integral_add (i.comp_fst _) (i.comp_snd _),integral_fun_fst (fun g : (ι → ℝ) => g e ^ 2),
    integral_fun_snd (fun g : (ι → ℝ) => g e ^ 2),probReal_univ,one_smul,a,one_add_one_eq_two]

def wccovHybrid (f : (ι → ℝ) → ℝ) (S : Finset (ι)) := ∫ x, wchybrid f S x ∂wctwins ι

theorem wcvariance_step (h : MemLp f 2 (white ι)) (b : wcEdgeBound f L) (he : e ∉ S) :
    wccovHybrid f S - wccovHybrid f (insert e S) ≤ 2*(L e)^2 := by
  have a : Integrable (fun x : wcTwins ι => (f x.1 - f (wcswitchAt {e} x)) *
      (f (wcswitchAt S x) - f (wcswitchAt (insert e S) x))) (wctwins ι) :=
    ((h.comp_measurePreserving measurePreserving_fst).sub
      (h.comp_measurePreserving (wcSwitchPreserves {e}))).integrable_mul
        ((h.comp_measurePreserving (wcSwitchPreserves S)).sub
          (h.comp_measurePreserving (wcSwitchPreserves (insert e S))))
  have p (x : wcTwins ι) : (f x.1 - f (wcswitchAt {e} x)) *
      (f (wcswitchAt S x) - f (wcswitchAt (insert e S) x)) ≤ 2*(L e)^2 * (x.1 e ^ 2 + x.2 e ^ 2) := by
    have l := b x.1 (wcswitchAt {e} x) e (fun i hi => by simp [wcswitchAt,hi])
    have r := b (wcswitchAt S x) (wcswitchAt (insert e S) x) e (fun i hi => by simp [wcswitchAt,hi])
    have m := mul_le_mul l r (abs_nonneg _) ((abs_nonneg _).trans l)
    rw [← abs_mul] at m
    refine ((le_abs_self _).trans m).trans ?_
    simp only [wcswitchAt,he,Finset.mem_singleton,Finset.mem_insert,if_true,
      true_or,if_false,← sq,mul_pow,sq_abs]
    nlinarith [sq_nonneg (L e*(x.1 e+x.2 e))]
  have d := integral_mono a ((wctwins_second e).1.const_mul (2*(L e)^2)) p
  rw [← wchybrid_difference h he,integral_const_mul,(wctwins_second e).2] at d
  unfold wccovHybrid
  linarith

theorem wcvariance_sum (h : MemLp f 2 (white ι)) (b : wcEdgeBound f L) (S : Finset (ι)) :
    wccovHybrid f ∅ - wccovHybrid f S ≤ ∑ e ∈ S, 2*(L e)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [sum_insert he]
    linarith [wcvariance_step h b he]

theorem wcindependent_variance (h : MemLp f 2 (white ι)) (b : wcEdgeBound f L) :
    (∫ g, (f g - ∫ x, f x ∂white ι)^2 ∂white ι) ≤ ∑ e, 2*(L e)^2 := by
  have a : wccovHybrid f ∅ = ∫ x, f x^2 ∂white ι := by
    have i := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
    have e (x : wcTwins ι) : wchybrid f ∅ x = (f x.1)^2 := by
      change f x.1 * f (wcswitchAt ∅ x) = _
      rw [show wcswitchAt ∅ x = x.1 by ext;simp [wcswitchAt],sq]
    simp only [wccovHybrid,e]
    rw [integral_prod _ (i.comp_fst _)]
    simp
  have d : wccovHybrid f Finset.univ = (∫ x, f x ∂white ι)^2 := by
    have e (x : wcTwins ι) : wchybrid f Finset.univ x = f x.1 * f x.2 := by
      rw [wchybrid,show wcswitchAt Finset.univ x = x.2 by ext;simp [wcswitchAt]]
    simp only [wccovHybrid,e,integral_prod_mul,sq]
  have p := wcvariance_sum h b Finset.univ
  rw [a,d] at p
  have i := h.integrable (by norm_num)
  have j := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  simp_rw [sub_sq]
  erw [integral_add (j.sub ((i.const_mul 2).mul_const _)) (integrable_const _),
    integral_sub j ((i.const_mul 2).mul_const _),integral_mul_const,integral_const_mul,
    integral_const,probReal_univ,one_smul]
  linarith


-- REPORTS
end SK
end
end
#check SK.wcltwo
#print axioms SK.wcltwo
#check SK.wctwins_second
#print axioms SK.wctwins_second
#check SK.wcvariance_step
#print axioms SK.wcvariance_step
#check SK.wcvariance_sum
#print axioms SK.wcvariance_sum
#check SK.wcindependent_variance
#print axioms SK.wcindependent_variance
