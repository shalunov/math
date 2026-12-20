module
public import SKBathCovariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι κ : Type} [MeasurableSpace P] [Fintype ι] [Fintype κ]
variable {μ : Measure P} [IsProbabilityMeasure μ]
variable {b d : P → ℝ} {F : ι → P → ℝ} {G : κ → P → ℝ}

theorem relative_expo (h : Tame b) (j : Tame d) :
    Real.log (expoZ μ (fun p => b p+d p)) =
    Real.log (expoZ μ b) + Real.log (expoZ (reweight μ b) d) := by
  have q := expo_pos (μ:=μ) (tame_add h j)
  have t := expo_pos (μ:=μ) h
  have e : expoZ (reweight μ b) d = expoZ μ (fun p => b p+d p) / expoZ μ b := by
    rw [expoZ,reweight,integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul h.1.exp.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ENNReal.toReal_ofReal (inv_nonneg.mpr t.le),smul_eq_mul,div_eq_inv_mul]
    simp only [expoZ,Real.exp_add,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  rw [e,Real.log_div q.ne' t.ne']
  ring

def logAdd (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (d : P → ℝ) (G : κ → P → ℝ) :=
  ∫ g : ι ⊕ κ → ℝ, Real.log (expoZ (reweight μ (gScore b F 1 (renorm 1) (g ∘ Sum.inl)))
    (gScore d G 1 (renorm 1) (g ∘ Sum.inr))) ∂white (ι ⊕ κ)

theorem wick_ratio (h : Tame b) (k : ∀ i, Tame (F i)) (u : Tame d) (l : ∀ i, Tame (G i)) :
    wickValue μ (fun p => b p+d p) (Sum.elim F G) = wickValue μ b F + logAdd μ b F d G := by
  let L := gLog μ b F 1 (renorm 1)
  let R := gLog μ (fun p => b p+d p) (Sum.elim F G) 1 (renorm 1)
  have a : Integrable R (white (ι ⊕ κ)) :=
    g_log_int (tame_add h u) (by rintro (i|i); exact k i; exact l i) _ _
  have c : Integrable (fun g => L (g ∘ Sum.inl)) (white (ι ⊕ κ)) :=
    (white_pair ι κ).integrable_comp_of_integrable ((g_log_int h k 1 (renorm 1)
      (μ:=μ)).comp_fst _)
  have t : (∫ g, L (g ∘ Sum.inl) ∂white (ι ⊕ κ)) = wickValue μ b F :=
    (white_split_int (fun z : (ι → ℝ) × (κ → ℝ) => L z.1)).trans
      (by rw [integral_fun_fst,probReal_univ,one_smul];rfl)
  have e : logAdd μ b F d G = ∫ g, R g - L (g ∘ Sum.inl) ∂white (ι ⊕ κ) := by
    apply integral_congr_ae
    filter_upwards with g
    have z : gScore (fun p => b p+d p) (Sum.elim F G) 1 (renorm 1) g =
        fun p => gScore b F 1 (renorm 1) (g ∘ Sum.inl) p +
          gScore d G 1 (renorm 1) (g ∘ Sum.inr) p := by
      funext p
      simp only [gScore,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,renorm,Pi.one_apply,
        Function.comp_apply]
      ring
    rw [show R g = _ from congrArg (fun f => Real.log (expoZ μ f)) z,
      relative_expo (score_tame h k _ _ _) (score_tame u l _ _ _)]
    unfold L gLog
    ring
  rw [e,integral_sub a c,t,add_sub_cancel]
  rfl

-- REPORTS
end SK
end
end
#check SK.relative_expo
#print axioms SK.relative_expo
#check SK.wick_ratio
#print axioms SK.wick_ratio
