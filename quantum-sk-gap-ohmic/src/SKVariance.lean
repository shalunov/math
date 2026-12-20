module
public import SKBondSwitch

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
open ProbabilityTheory
variable {S : Finset (Bond n)} {e : Bond n} {f : Sample n → ℝ} {L : ℝ}

def EdgeBound (f : Sample n → ℝ) (L : ℝ) :=
  ∀ (x y : Sample n) (e : Bond n), (∀ i, i ≠ e → x i = y i) →
    |f x - f y| ≤ L * |x e - y e|

theorem twins_second (e : Bond n) :
    Integrable (fun x : Twins n => x.1 e ^ 2 + x.2 e ^ 2) (twins n) ∧
    (∫ x, x.1 e ^ 2 + x.2 e ^ 2 ∂twins n) = 2 := by
  have i : Integrable (fun g => g e ^ 2) (disorder n) :=
    (memLp_two_iff_integrable_sq (ltwo e).aestronglyMeasurable).mp (ltwo e)
  have a : (∫ g, g e ^ 2 ∂disorder n) = 1 := by simp only [sq,orthogonal,if_true]
  refine ⟨(i.comp_fst _).add (i.comp_snd _),?_⟩
  rw [integral_add (i.comp_fst _) (i.comp_snd _),integral_fun_fst (fun g : Sample n => g e ^ 2),
    integral_fun_snd (fun g : Sample n => g e ^ 2),probReal_univ,one_smul,a,one_add_one_eq_two]

def covHybrid (f : Sample n → ℝ) (S : Finset (Bond n)) := ∫ x, hybrid f S x ∂twins n

theorem variance_step (h : MemLp f 2 (disorder n)) (b : EdgeBound f L) (he : e ∉ S) :
    covHybrid f S - covHybrid f (insert e S) ≤ 2*L^2 := by
  have a : Integrable (fun x : Twins n => (f x.1 - f (switchAt {e} x)) *
      (f (switchAt S x) - f (switchAt (insert e S) x))) (twins n) :=
    ((h.comp_measurePreserving measurePreserving_fst).sub
      (h.comp_measurePreserving (switch_preserves {e}))).integrable_mul
        ((h.comp_measurePreserving (switch_preserves S)).sub
          (h.comp_measurePreserving (switch_preserves (insert e S))))
  have p (x : Twins n) : (f x.1 - f (switchAt {e} x)) *
      (f (switchAt S x) - f (switchAt (insert e S) x)) ≤ 2*L^2 * (x.1 e ^ 2 + x.2 e ^ 2) := by
    have l := b x.1 (switchAt {e} x) e (fun i hi => by simp [switchAt,hi])
    have r := b (switchAt S x) (switchAt (insert e S) x) e (fun i hi => by simp [switchAt,hi])
    have m := mul_le_mul l r (abs_nonneg _) ((abs_nonneg _).trans l)
    rw [← abs_mul] at m
    refine ((le_abs_self _).trans m).trans ?_
    simp only [switchAt,he,Finset.mem_singleton,Finset.mem_insert,if_true,
      true_or,if_false,← sq,mul_pow,sq_abs]
    nlinarith [sq_nonneg (L*(x.1 e+x.2 e))]
  have d := integral_mono a ((twins_second e).1.const_mul (2*L^2)) p
  rw [← hybrid_difference h he,integral_const_mul,(twins_second e).2] at d
  unfold covHybrid
  linarith

theorem variance_sum (h : MemLp f 2 (disorder n)) (b : EdgeBound f L) (S : Finset (Bond n)) :
    covHybrid f ∅ - covHybrid f S ≤ S.card * (2*L^2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [card_insert_of_notMem he,Nat.cast_add,Nat.cast_one]
    linarith [variance_step h b he]

theorem independent_variance (h : MemLp f 2 (disorder n)) (b : EdgeBound f L) :
    (∫ g, (f g - ∫ x, f x ∂disorder n)^2 ∂disorder n) ≤ n^2 * (2*L^2) := by
  have a : covHybrid f ∅ = ∫ x, f x^2 ∂disorder n := by
    have i := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
    have e (x : Twins n) : hybrid f ∅ x = (f x.1)^2 := by
      change f x.1 * f (switchAt ∅ x) = _
      rw [show switchAt ∅ x = x.1 by ext;simp [switchAt],sq]
    simp only [covHybrid,e]
    rw [integral_prod _ (i.comp_fst _)]
    simp
  have d : covHybrid f Finset.univ = (∫ x, f x ∂disorder n)^2 := by
    have e (x : Twins n) : hybrid f Finset.univ x = f x.1 * f x.2 := by
      rw [hybrid,show switchAt Finset.univ x = x.2 by ext;simp [switchAt]]
    simp only [covHybrid,e,integral_prod_mul,sq]
  have p := variance_sum h b Finset.univ
  rw [a,d,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq] at p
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
#check SK.twins_second
#print axioms SK.twins_second
#check SK.variance_step
#print axioms SK.variance_step
#check SK.variance_sum
#print axioms SK.variance_sum
#check SK.independent_variance
#print axioms SK.independent_variance
