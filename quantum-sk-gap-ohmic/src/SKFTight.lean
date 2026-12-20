module
public import SKFTails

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


variable [IsProbabilityMeasure α] {i j : ℕ → ℕ}

theorem uniform_tails (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] {ε : ℝ} (p : 0 < ε) :
    ∃ R : ℝ, ∀ (k i : ℕ), i ≤ k+1 →
      (forwardGrid hg hb X α k i).toMeasure.real (Set.Icc (-R) R)ᶜ ≤ ε := by
  let A := heatModulus (2*β)+heatModulus β
  have a : 0 ≤ A := add_nonneg (modulus_positive _) (modulus_positive _)
  let R := (A+1)/ε
  have b : 0 < R := by unfold R;positivity
  refine ⟨R,fun k i h => ?_⟩
  apply le_of_mul_le_mul_left _ b
  exact (grid_tail hg hb X h R).trans (by unfold R; rw [div_mul_cancel₀ _ p.ne'];exact le_add_of_nonneg_right zero_le_one)

theorem forward_compact (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (a : tracks i t) :
    ∃ (η : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => forwardGrid hg hb X α (φ n) (i (φ n))) atTop (𝓝 η) := by
  let U := fun k => forwardGrid hg hb X α k (i k)
  have v : IsCompact (closure (Set.range U)) := by
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε he
    obtain ⟨r,b,c⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
    have p : 0 < (r:ℝ) := by exact_mod_cast b
    obtain ⟨R,u⟩ := uniform_tails hg hb X α p
    refine ⟨Set.Icc (-R) R,isCompact_Icc,?_⟩
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    apply le_trans _ c.le
    rw [←ENNReal.ofReal_coe_nnreal,ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) p.le]
    exact u _ _ (a.1 k)
  obtain ⟨η,_,φ,m,e⟩ := v.tendsto_subseq (x:=U) (fun k => subset_closure (Set.mem_range_self _))
  exact ⟨η,φ,m,e⟩

theorem weak_test {η : ProbabilityMeasure ℝ} {Y : ℕ → ProbabilityMeasure ℝ}
    (q : Tendsto Y atTop (𝓝 η)) (a : Continuous F) (b : Tame F) :
    Tendsto (fun n => ∫ x, F x ∂(Y n).toMeasure) atTop (𝓝 (∫ x, F x ∂η.toMeasure)) := by
  obtain ⟨_,c,u⟩ := b
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp q
    (BoundedContinuousFunction.ofNormedAddCommGroup F a c (fun x => (Real.norm_eq_abs _).trans_le (u _)))

theorem weak_free {η : ProbabilityMeasure ℝ} {Y : ℕ → ProbabilityMeasure ℝ}
    (q : Tendsto Y atTop (𝓝 η)) (a : Continuous F) (b : Tame F) {d : ℝ} (p : d ≠ 0) :
    Tendsto (fun n => freeMoment (Y n).toMeasure F d) atTop (𝓝 (freeMoment η.toMeasure F d)) := by
  simp only [freeMoment,logDraw,if_neg p]
  exact ((weak_test q (F:=fun x => Real.exp (d*F x)) (by fun_prop)
    (tame_exp (tame_mul (tame_const d) b))).log
    (integral_exp_pos ((tame_light η.toMeasure b).2 d)).ne').div_const d
-- REPORTS
end SK
end
end
#check SK.uniform_tails
#print axioms SK.uniform_tails
#check SK.forward_compact
#print axioms SK.forward_compact
#check SK.weak_test
#print axioms SK.weak_test
#check SK.weak_free
#print axioms SK.weak_free
