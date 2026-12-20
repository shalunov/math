module
public import SKProjectedTail
public import SKChernoff

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem part_mgf (hn : 0 < n) (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β) (θ : ℝ) :
    let μ := gibbsLoops d Γ β
    (∫ z, Real.exp (θ*n*partSq β z) ∂μ.prod μ) ≤ 2*tiltBill n Γ β θ := by
  let μ := gibbsLoops d Γ β
  have i : IsProbabilityMeasure μ := gibbs_probability d hg hb.le
  have s := tame_exp (tame_mul (tame_const (θ*n)) (part_tame β n))
  change (∫ z, Real.exp (θ*n*partSq β z) ∂μ.prod μ) ≤ _
  rw [integral_prod_symm _ (tame_int s)]
  refine (integral_mono (tame_int (tame_avg (tame_swap s) μ)) (integrable_const (2*tiltBill n Γ β θ))
    (fun q => ?_)).trans_eq (by simp)
  let f := fun (p : History n) (t : ℝ) => θ*n*clockVar clock (fun u => crossQ β p q (u,t))
  have r : Tame (Function.uncurry f) :=
    tame_mul (tame_const (θ*n)) (pair_tame (r:=fun a : History n × ℝ => ((a.1,q),a.2))
      (tame_var (slice_tame β n) clock) ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  have e := mix_tail (μ:=μ) (ν:=clock) (f:=f) r (Eventually.of_forall
    (fun t => projection_mgf hn d (spinPath q (β*t)) hg hb θ))
  simpa only [f,integral_const_mul,partSq] using e

theorem split_mgf (hn : 0 < n) (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β) {θ : ℝ} (ht : 0 < θ) :
    let μ := gibbsLoops d Γ β
    (∫ z, Real.exp (θ*n/2*nonstaticSq β z) ∂μ.prod μ) ≤ 4*tiltBill n Γ β θ := by
  let μ := gibbsLoops d Γ β
  have i : IsProbabilityMeasure μ := gibbs_probability d hg hb.le
  have e := tame_mul (tame_const (θ*n)) (part_tame β n)
  have l : (∫ z, Real.exp (θ*n*partSq β z) ∂μ.prod μ) ≤ 2*tiltBill n Γ β θ :=
    part_mgf hn d hg hb θ
  have k : (∫ z, Real.exp (θ*n*partSq β z.swap) ∂μ.prod μ) ≤ 2*tiltBill n Γ β θ := by
    rw [integral_prod_swap (f:=fun z : Replicas n => Real.exp (θ*n*partSq β z))]
    exact l
  rw [show 4*tiltBill n Γ β θ = 2*(2*tiltBill n Γ β θ) by ring]
  refine exp_either (tame_mul (tame_const (θ*n/2)) (nonstatic_tame β n))
    e (tame_swap e) (fun z => ?_) l k
  have u := mul_le_mul_of_nonneg_left (nonstatic_split β z) (show 0 ≤ θ*n by positivity)
  by_cases a : θ*n/2*nonstaticSq β z ≤ θ*n*partSq β z
  · exact Or.inl a
  · right
    change _ ≤ θ*n*partSq β z.swap
    linarith

-- REPORTS
end SK
end
end
#check SK.part_mgf
#print axioms SK.part_mgf
#check SK.split_mgf
#print axioms SK.split_mgf
