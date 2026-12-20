module
public import SKBathTop

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem exact_mark_transfer (hg : 0 ≤ Γ) (hb : 0 < β)
    {r a : ℝ} (ha : 5*r ≤ a) (hd : 3*r ≤ β^2/4*ε^2)
    {g : Sample n} (l : Real.exp (-(n*r)) ≤ bathRatio Γ β K D g)
    (s : let ν := tiltedPathLaw Γ β K g
         (ν.prod ν).real (nonstaticEvent β ε n) ≤ Real.exp (-(a*n)))
    {μ : Measure (History n)} [IsProbabilityMeasure μ] {b : ℝ} (v : b ≤ n*r)
    (h : Costs μ (correctedLaw Γ β (shiftedMark (β^2/4) K D) g) b) :
    Suppressed β ε r D μ := by
  have := tilted_prob hg hb K g
  have m := cost_chain h (bath_cost hg hb g l)
  constructor
  · refine (h _ (far_bath_meas β ε D n)).trans
      ((mul_le_mul_of_nonneg_left (bath_diag hg hb g l ε) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)]
  refine (cost_prod m _).trans ((mul_le_mul_of_nonneg_left s (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)]

theorem physical_rate_transfer (hg : 0 ≤ Γ) (hb : 0 < β) (he : 0 < ε)
    (d : D ∈ optimizerSet β (physicalF Γ β) K) {a : ℝ} (p : 0 < a)
    (j : ∀ᶠ n in atTop, ∀ g : Sample n,
      let ν := tiltedPathLaw Γ β K g
      (ν.prod ν).real (nonstaticEvent β ε n) ≤ Real.exp (-(a*n))) :
    ∃ r : ℝ, 0 < r ∧ BathConclusion Γ β ε r K D ∧ BondConclusion Γ β ε r K D := by
  let r := min (a/5) (β^2/4*ε^2/3)
  have u : 0 < r := by unfold r;positivity
  have h : 5*r ≤ a := by linarith [show r ≤ a/5 from min_le_left ..]
  have v : 3*r ≤ β^2/4*ε^2 := by linarith [show r ≤ β^2/4*ε^2/3 from min_le_right ..]
  suffices f : BathConclusion Γ β ε r K D by
    refine ⟨r,u,f,?_⟩
    obtain ⟨c,i,b⟩ := bond_exception hg hb d u
    obtain ⟨_,_,z⟩ := f
    refine ⟨c,i,?_⟩
    filter_upwards [b,z] with n hn l
    exact ⟨hn,fun J => l.2 (padBonds J)⟩
  obtain ⟨c,i,b⟩ := bath_exception hg hb d u
  refine ⟨c,i,?_⟩
  have w := (tendsto_natCast_atTop_atTop.atTop_mul_const u).eventually
    (eventually_ge_atTop (4*cavityCost β))
  filter_upwards [eventually_gt_atTop 0,b,j,w] with n hn z t y
  refine ⟨z,fun g l => ?_⟩
  have e : g ∉ energyOut n := fun q => l (Or.inr q)
  have m : touchLoss Γ β K D g < r := lt_of_not_ge (fun q => l (Or.inl q))
  have q : Real.exp (-(n*r)) ≤ bathRatio Γ β K D g := by
    rw [ratio_exp hg hb K D hn,Real.exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _))
  let X := shiftedMark (β^2/4) K D
  have o := corrected_prob hg hb X g
  have o' := cavity_prob hg hb X g
  have r0 : 0 ≤ (n:ℝ)*r := by positivity
  have base : Costs (correctedLaw Γ β X g) (correctedLaw Γ β X g) 0 :=
    fun A _ => by simp
  refine ⟨exact_mark_transfer hg hb h v q (t _) r0 base,
    exact_mark_transfer hg hb h v q (t _) (by linarith : 2*cavityCost β ≤ n*r)
      (cavity_cost hg hb X e),fun V M B => ?_⟩
  have o'' := reweight_prob (cavityBath Γ β X g) (V:=V) ⟨M,_,B⟩
  exact exact_mark_transfer hg hb h v q (t _) (by linarith : 2*(n*r/4)+2*cavityCost β ≤ n*r)
    (perturbed_cost hg hb X e M B)

-- REPORTS
end SK
end
end
#check SK.exact_mark_transfer
#print axioms SK.exact_mark_transfer
#check SK.physical_rate_transfer
#print axioms SK.physical_rate_transfer
