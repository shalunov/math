module
public import SKTSlopeGrid

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem rounded_limit (u : ↥Band) :
    Tendsto (fun k => (rounded k u).val) atTop (𝓝 (max u.val 0)) := by
  rcases le_total 0 u.val with a|a
  · rw [max_eq_left a]
    exact tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [dist_comm,Real.dist_eq]; exact (mesh_error i a).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  rw [max_eq_right a]
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => by
    simp [rounded,level,meshIndex,Nat.floor_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg a (by positivity : (0:ℝ) ≤ (k:ℝ)+1))])

theorem price_lipschitz [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) :
    LipschitzWith (NNReal.mk (β^2/2) (div_nonneg (sq_nonneg _) (by norm_num))) (priceRate Γ β X α) := by
  have b {u v : ↥Band} (h : u.val ≤ v.val) :
      |priceRate Γ β X α u - priceRate Γ β X α v| ≤ (β^2/2)*|u.val-v.val| := by
    have j := le_of_tendsto_of_tendsto
      ((mesh_clock_converges (α:=α) hg hb X u).sub (mesh_clock_converges hg hb X v)).abs
      (((rounded_limit v).sub (rounded_limit u)).const_mul (β^2/2))
      (Eventually.of_forall (grid_slope hg hb X h))
    apply j.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases max_choice v.val 0 with e|e <;> rw [e] <;> linarith [le_max_left u.val (0:ℝ),le_max_right u.val (0:ℝ)]
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq,Subtype.dist_eq,Real.dist_eq]
  rcases le_total u.val v.val with h|h
  · exact b h
  rw [abs_sub_comm,abs_sub_comm u.val]
  exact b h

variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem selected_rate_contact (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) :
    let X := shiftedMark (β^2/4) 0 D
    ∀ u ∈ (overlapMarginal ρ).support,
      priceRate Γ β X (overlapMarginal ρ) u = β^2/4*(secondMass ρ - u.val^2) := by
  intro X
  let α := overlapMarginal ρ
  let F := priceRate Γ β X α
  let G := fun u : ↥Band => β^2/4*(secondMass ρ - u.val^2)
  have c : Continuous F := (price_lipschitz hg hb X).continuous
  have j : Continuous G := by unfold G; fun_prop
  have i := compact_int α c
  have m := compact_int α j
  have l : ∀ᵐ y ∂α, 0 ≤ F y - G y := by
    filter_upwards [Measure.support_mem_ae] with y hy
    exact sub_nonneg.mpr (price_rate_lower hg hb e d s a y (a.2.1 y hy).1)
  have r : ∀ᵐ y ∂α, F y - G y = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae l (i.sub m)).mp (by
      rw [integral_sub i m,show (∫ y, F y ∂α) = 0 from price_centered hg hb X]
      unfold G
      rw [integral_const_mul,integral_sub (integrable_const _)
        (compact_int α (show Continuous (fun y : ↥Band => y.val^2) by fun_prop)),
        integral_const,probReal_univ,one_smul,secondMass]
      unfold α;ring)
  exact fun _ h => sub_eq_zero.mp
    (Measure.support_subset_of_isClosed (isClosed_eq (c.sub j) continuous_const) r h)

-- REPORTS
end SK
end
end
#check SK.rounded_limit
#print axioms SK.rounded_limit
#check SK.price_lipschitz
#print axioms SK.price_lipschitz
#check SK.selected_rate_contact
#print axioms SK.selected_rate_contact
