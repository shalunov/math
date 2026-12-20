module
public import SKWickCompare

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {ι : Type} [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {V f g : P → ℝ}
variable {b : P → ℝ} {F : ι → P → ℝ} {a c u v : ι → ℝ}

variable {Q κ : Type} [MeasurableSpace Q] [Fintype κ]
    {ν : Measure Q} [IsProbabilityMeasure ν] {d : Q → ℝ} {G : κ → Q → ℝ}

omit [IsProbabilityMeasure μ] in
theorem wick_push (b : Q → ℝ) (F : ι → Q → ℝ)
    (h : Measurable b) (k : ∀ i, Measurable (F i)) {f : P → Q} (hf : Measurable f) :
    wickValue (μ.map f) b F = wickValue μ (fun p => b (f p)) (fun i p => F i (f p)) := by
  unfold wickValue gValue gLog expoZ
  apply integral_congr_ae
  filter_upwards with g
  have m : Measurable (gScore b F 1 (renorm 1) g) := by
    unfold gScore
    exact h.add (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_const.mul (k i)).add (measurable_const.mul ((k i).mul (k i))))
  rw [integral_map hf.aemeasurable m.exp.aestronglyMeasurable]
  rfl

def pairMark (b : P → ℝ) (d : Q → ℝ) (z : P × Q) := b z.1 + d z.2
def pairField (F : ι → P → ℝ) (G : κ → Q → ℝ) : ι ⊕ κ → P × Q → ℝ :=
  Sum.elim (fun i z => F i z.1) (fun i z => G i z.2)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem wick_factor (b : P → ℝ) (F : ι → P → ℝ) (d : Q → ℝ) (G : κ → Q → ℝ)
    [SFinite μ] [SFinite ν] (g : ι ⊕ κ → ℝ) :
    expoZ (μ.prod ν) (gScore (pairMark b d) (pairField F G) 1 (renorm 1) g) =
    expoZ μ (gScore b F 1 (renorm 1) (g ∘ Sum.inl)) *
    expoZ ν (gScore d G 1 (renorm 1) (g ∘ Sum.inr)) := by
  unfold expoZ
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Real.exp_add]
  congr 1
  simp only [gScore,pairMark,pairField,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,renorm,Pi.one_apply]
  ring

theorem wick_product (h : Tame b) (k : ∀ i, Tame (F i)) (u : Tame d) (l : ∀ i, Tame (G i)) :
    wickValue (μ.prod ν) (pairMark b d) (pairField F G) =
      wickValue μ b F + wickValue ν d G := by
  let L := gLog μ b F 1 (renorm 1)
  let R := gLog ν d G 1 (renorm 1)
  have e (g : ι ⊕ κ → ℝ) :
      gLog (μ.prod ν) (pairMark b d) (pairField F G) 1 (renorm 1) g =
        L (g ∘ Sum.inl) + R (g ∘ Sum.inr) := by
    rw [gLog,wick_factor,Real.log_mul (expo_pos (score_tame h k _ _ _)).ne'
      (expo_pos (score_tame u l _ _ _)).ne']
    rfl
  have i : Integrable (fun z : (ι → ℝ) × (κ → ℝ) => L z.1) ((white ι).prod (white κ)) :=
    measurePreserving_fst.integrable_comp_of_integrable (g_log_int h k _ _)
  have j : Integrable (fun z : (ι → ℝ) × (κ → ℝ) => R z.2) ((white ι).prod (white κ)) :=
    measurePreserving_snd.integrable_comp_of_integrable (g_log_int u l _ _)
  unfold wickValue gValue
  rw [funext e]
  exact (white_split_int (fun z => L z.1 + R z.2)).trans
    (by rw [integral_add i j,integral_fun_fst,integral_fun_snd,probReal_univ,probReal_univ,
      one_smul,one_smul])

-- REPORTS
end SK
end
end
#check SK.wick_push
#print axioms SK.wick_push
#check SK.wick_factor
#print axioms SK.wick_factor
#check SK.wick_product
#print axioms SK.wick_product
