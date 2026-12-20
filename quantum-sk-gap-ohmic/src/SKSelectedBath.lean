module
public import SKBathSuppression

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

def BathConclusion (Γ β ε r : ℝ) (K D : Kern) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    (disorder n).real (badBath Γ β r K D n) ≤ Real.exp (-(n*c)) ∧
    ∀ g ∉ badBath Γ β r K D n,
      let X := shiftedMark (β^2/4) K D
      Suppressed β ε r D (correctedLaw Γ β X g) ∧
      Suppressed β ε r D (cavityBath Γ β X g) ∧
      ∀ V : History n → ℝ, Measurable V → (∀ p, |V p| ≤ n*r/4) →
        Suppressed β ε r D (reweight (cavityBath Γ β X g) V)

theorem selected_bath (hg : 0 ≤ Γ) (hb : 0 < β) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Kern, ‖K‖ ≤ r → ∀ D ∈ optimizerSet β (physicalF Γ β) K,
      BathConclusion Γ β ε r K D := by
  obtain ⟨a,p,j⟩ := two_replica_exp hg hb he
  let r := min (a/9) (β^2/4*ε^2/3)
  have u : 0 < r := by unfold r;positivity
  have h : 9*r ≤ a := by linarith [show r ≤ a/9 from min_le_left ..]
  have v : 3*r ≤ β^2/4*ε^2 := by linarith [show r ≤ β^2/4*ε^2/3 from min_le_right ..]
  refine ⟨r,u,fun K k D d => ?_⟩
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
  refine ⟨suppress_transfer hg hb h v k q (t _) r0 base,
    suppress_transfer hg hb h v k q (t _) (by linarith : 2*cavityCost β ≤ n*r)
      (cavity_cost hg hb X e),fun V M B => ?_⟩
  have o'' := reweight_prob (cavityBath Γ β X g) (V:=V) ⟨M,_,B⟩
  exact suppress_transfer hg hb h v k q (t _) (by linarith : 2*(n*r/4)+2*cavityCost β ≤ n*r)
    (perturbed_cost hg hb X e M B)

theorem unmarked_bath (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ BathConclusion Γ β ε r 0 D := by
  obtain ⟨r,p,t⟩ := selected_bath hg hb he
  exact ⟨r,p,t 0 (by simpa using p.le) D d⟩

theorem removed_bath (hg : 0 ≤ Γ) (hb : 0 < β) {Y J : ℕ → Kern}
    (s : Tendsto J atTop (𝓝 0)) (d : ∀ j, Y j ∈ optimizerSet β (physicalF Γ β) (J j)) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, BathConclusion Γ β ε r (J j) (Y j) := by
  obtain ⟨r,p,t⟩ := selected_bath hg hb he
  exact ⟨r,p,(s.norm.eventually (gt_mem_nhds (by simpa using p : ‖(0:Kern)‖ < r))).mono
    (fun j a => t _ a.le _ (d j))⟩

-- REPORTS
end SK
end
end
#check SK.selected_bath
#print axioms SK.selected_bath
#check SK.unmarked_bath
#print axioms SK.unmarked_bath
#check SK.removed_bath
#print axioms SK.removed_bath
