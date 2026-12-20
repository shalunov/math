module
public import SKDiagonalError

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

theorem diagonal_suppression (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2) (j : ℕ)
    {δ : ℝ} (p : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Kern, ‖K‖ ≤ r → ∀ D ∈ optimizerSet β (physicalF Γ β) K,
      let X := shiftedMark (β^2/4) K D
      ∀ᶠ n in atTop, ∀ a : ℕ → ℝ, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) →
        (∫ z, diagBill Γ β γ X a D j z ∂combinedLaw n) < δ := by
  let ε := δ/2/((j:ℝ)+1)
  have he : 0 < ε := by unfold ε;positivity
  have t : (j:ℝ)*ε < δ := by
    have w : ((j:ℝ)+1)*ε = δ/2 := mul_div_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨r,b,s⟩ := selected_original hg hb he
  refine ⟨r,b,?_⟩
  intro K y D d X
  obtain ⟨c,u,v⟩ := (s K y D d).1
  have f := (((volume_exp_zero b 2).add (((volume_exp_zero u 1).add
    (volume_exp_zero one_pos 4)).mul_const 2)).const_add ((j:ℝ)*ε))
  simp only [mul_one,one_mul,add_zero,zero_mul] at f
  filter_upwards [eventually_gt_atTop 0,v,small_powers h b,f.eventually (gt_mem_nhds t)]
    with n hn q w l a ha
  let S := badBath Γ β r K D n ×ˢ (Set.univ : Set (PowerDraw n)) ∪
    (Set.univ : Set (Sample n)) ×ˢ badPowers n
  have m : (combinedLaw n).real S ≤ Real.exp (-(n*c)) + 4*Real.exp (-(n:ℝ)) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [combinedLaw,measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,one_mul,mul_one]
    exact add_le_add q.1 (power_rate hn)
  refine (mean_exception (S:=S) (diag_bill_int hg hb hn ha γ X D j)
    (show 0 ≤ (j:ℝ)*ε + Real.exp (-(n*r))*2 by positivity) (C:=2) ?_ ?_).trans_lt ?_
  · filter_upwards [live_ae hg hb hn γ ha X] with z i
    have := i.1
    exact diag_bill_cap ..
  · intro z g
    have i : z.1 ∉ badBath Γ β r K D n := fun x => g (Or.inl ⟨x,trivial⟩)
    have o : z.2 ∉ badPowers n := fun x => g (Or.inr ⟨trivial,x⟩)
    have := cavity_prob hg hb X z.1
    have : IsProbabilityMeasure (livePaths Γ β γ X a z) := reweight_prob _ (draw_tame hn β γ ha o)
    exact diag_outside hb he ((q.2 z.1 i).2.2 _ (common_meas β γ a z.2)
      (fun p => (uniform_cost hn o β γ a ha p).2.trans (w _ o))) j
  · linarith

-- REPORTS
end SK
end
end
#check SK.diagonal_suppression
#print axioms SK.diagonal_suppression
