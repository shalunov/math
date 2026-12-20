module
public import SKTestedVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι κ : Type} [MeasurableSpace P] [Fintype ι] [Fintype κ]
variable {μ : Measure P} [IsProbabilityMeasure μ]
variable {b d : P → ℝ} {F : ι → P → ℝ} {G : κ → P → ℝ} {C : ℝ}

def liveRef (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (g : ι → ℝ) :=
  reweight μ (gScore b F 1 (renorm 1) g)

theorem split_log_int (h : Tame b) (k : ∀ i, Tame (F i)) (u : Tame d) (l : ∀ i, Tame (G i)) :
    Integrable (fun z : (ι → ℝ) × (κ → ℝ) =>
      gLog (liveRef μ b F z.1) d G 1 (renorm 1) z.2) ((white ι).prod (white κ)) := by
  apply ((white_pair ι κ).integrable_comp_emb (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : ι ⊕ κ => ℝ)).measurableEmbedding).mp
  let L := gLog μ b F 1 (renorm 1)
  let R := gLog μ (fun p => b p+d p) (Sum.elim F G) 1 (renorm 1)
  have a : Integrable R (white (ι ⊕ κ)) :=
    g_log_int (tame_add h u) (by rintro (i|i); exact k _; exact l _) _ _
  have c : Integrable (fun g => L (g ∘ Sum.inl)) (white (ι ⊕ κ)) :=
    (white_pair ι κ).integrable_comp_of_integrable ((g_log_int h k 1 (renorm 1)
      (μ:=μ)).comp_fst _)
  apply (a.sub c).congr
  filter_upwards with g
  have z : gScore (fun p => b p+d p) (Sum.elim F G) 1 (renorm 1) g =
      fun p => gScore b F 1 (renorm 1) (g ∘ Sum.inl) p +
        gScore d G 1 (renorm 1) (g ∘ Sum.inr) p := by
    funext p
    simp only [gScore,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,renorm,Pi.one_apply,
      Function.comp_apply]
    ring
  change R g - L (g ∘ Sum.inl) = _
  rw [show R g = _ from congrArg (fun f => Real.log (expoZ μ f)) z,
    relative_expo (score_tame h k _ _ _) (score_tame u l _ _ _)]
  exact add_sub_cancel_left _ _

theorem conditional_wick (h : Tame b) (k : ∀ i, Tame (F i)) (u : Tame d) (l : ∀ i, Tame (G i)) :
    Integrable (fun g => wickValue (liveRef μ b F g) d G) (white ι) ∧
    logAdd μ b F d G = ∫ g, wickValue (liveRef μ b F g) d G ∂white ι := by
  have j := split_log_int (μ:=μ) h k u l
  exact ⟨j.integral_prod_left,(white_split_int (fun z : (ι → ℝ) × (κ → ℝ) => gLog (liveRef μ b F z.1) d G 1 (renorm 1) z.2)).trans (integral_prod _ j)⟩

-- REPORTS
end SK
end
end
#check SK.split_log_int
#print axioms SK.split_log_int
#check SK.conditional_wick
#print axioms SK.conditional_wick
