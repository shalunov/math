module
public import SKWickRatio

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι κ : Type} [MeasurableSpace P] [Fintype ι] [Fintype κ]
variable {μ : Measure P} [IsProbabilityMeasure μ]
variable {b d : P → ℝ} {F : ι → P → ℝ} {G : κ → P → ℝ}

theorem white_mean (e : ι) : (∫ g, g e ∂white ι) = 0 := by
  have r : (white ι).map (fun g => g e) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) e).map_eq
  rw [← integral_id_gaussianReal (v:=1) (μ:=(0:ℝ)),← r,
    integral_map (φ:=fun g : ι → ℝ => g e) (μ:=white ι) (f:=fun x : ℝ => x) (measurable_pi_apply e).aemeasurable aestronglyMeasurable_id]

theorem last_charge (h : Tame b) (k : ∀ i, Tame (F i)) (x : ℝ) :
    wickValue μ b (Sum.elim F (fun _ : Unit => fun _ => x)) =
      wickValue μ b F - x^2/2 := by
  have u := wick_ratio (μ:=μ) h k (tame_const 0) (fun _ : Unit => tame_const x)
  simp only [add_zero] at u
  rw [u]
  have a (g : ι ⊕ Unit → ℝ) :
      Real.log (expoZ (reweight μ (gScore b F 1 (renorm 1) (g ∘ Sum.inl)))
        (gScore (fun _ => 0) (fun _ : Unit => fun _ => x) 1 (renorm 1) (g ∘ Sum.inr))) =
        g (.inr ())*x - x^2/2 := by
    have := reweight_prob μ (score_tame h k 1 (renorm 1) (g ∘ Sum.inl))
    simp [expoZ,gScore,renorm]
    ring
  rw [logAdd,funext a,integral_sub ((white_int _).mul_const _) (integrable_const _),
    integral_mul_const,white_mean,integral_const,probReal_univ,one_smul]
  ring

theorem diagonal_split (h : Tame b) (k : ∀ i, Tame (F i)) (l : ∀ i, Tame (G i)) (x : ℝ)
    (r : ∀ p q, (∑ i, F i p * F i q) + x^2 = ∑ i, G i p * G i q) :
    wickValue μ b G = wickValue μ b F - x^2/2 := by
  let H := Sum.elim F (fun _ : Unit => fun _ => x)
  have u (i) : Tame (H i) := by cases i;exact k _;exact tame_const _
  have e (p q) : ∑ i, H i p * H i q = ∑ i, G i p * G i q := by
    simp [H,Fintype.sum_sum_type,← r p q,sq]
  rw [← last_charge (μ:=μ) h k x]
  exact le_antisymm (wick_compare h l u (fun p q => (e p q).le))
    (wick_compare h u l (fun p q => (e p q).ge))

-- REPORTS
end SK
end
end
#check SK.white_mean
#print axioms SK.white_mean
#check SK.last_charge
#print axioms SK.last_charge
#check SK.diagonal_split
#print axioms SK.diagonal_split
