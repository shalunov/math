module
public import SKClockRailFrame
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Set Finset ProbabilityTheory
open scoped ENNReal Classical Function
namespace SK
namespace ProjectedOverlap

private theorem basis_countable {J : Type} (b : HilbertBasis J ℝ ClockVector) : Countable J := by
  have : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology ClockVector := inferInstance
  let B (j : J) := Metric.ball (b j) (1/2)
  have hd : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hh : dist (b i) (b j)<1 := by
      have hi' : dist (b i) x<1/2 := by rw [dist_comm];exact hi
      have hj' : dist x (b j)<1/2 := hj
      linarith only [dist_triangle (b i) x (b j),hi',hj']
    have hs : dist (b i) (b j)^2=2 := by
      rw [dist_eq_norm,norm_sub_sq_real,b.orthonormal.norm_eq_one,
        b.orthonormal.norm_eq_one,b.orthonormal.inner_eq_zero hij]
      norm_num
    nlinarith only [hs,hh,dist_nonneg (x:=b i) (y:=b j)]
  exact hd.countable_of_isOpen_disjoint (fun _=>Metric.isOpen_ball)
    (fun j=>⟨b j,Metric.mem_ball_self (by norm_num)⟩)

private theorem tail_integral_net (ν : Measure (Rail 1)) [IsProbabilityMeasure ν]
    {J : Type} (b : HilbertBasis J ℝ ClockVector) :
    Tendsto (fun s : Finset J=>∫ x,‖tailRail (fun j : s=>b j) x‖^2 ∂ν) atTop (𝓝 0) := by
  have := basis_countable b
  have hOn (S : Finset J) : Orthonormal ℝ (fun j : S=>b j) :=
    b.orthonormal.comp (fun j : S=>j.val) Subtype.val_injective
  have hpoint (x : Rail 1) : Tendsto (fun S : Finset J=>‖tailRail (fun j : S=>b j) x‖^2)
    atTop (𝓝 0) := by
    have hS := (b.hasSum_inner_mul_inner (spinVector x) (spinVector x))
    have hEq (j : J) : inner ℝ (spinVector x) (b j) * inner ℝ (b j) (spinVector x) =
        (inner ℝ (b j) (spinVector x))^2 := by rw [real_inner_comm (spinVector x),pow_two]
    simp_rw [hEq,real_inner_self_eq_norm_sq,spinVector_unit,one_pow] at hS
    have q : Tendsto (fun S : Finset J=>∑ j∈S, (inner ℝ (b j) (spinVector x))^2) atTop (𝓝 1) := hS
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub q
    rw [sub_self] at hh
    apply hh.congr'
    filter_upwards with S
    rw [rail_tail_norm_sq (hOn S)]
    simp only [railFeature]
    congr 1
    exact (Finset.sum_coe_sort S (fun j=>inner ℝ (b j) (spinVector x)^2)).symm

  have hc := tendsto_integral_filter_of_dominated_convergence
    (μ:=ν) (F:=fun S : Finset J=>fun x=>‖tailRail (fun j : S=>b j) x‖^2)
    (f:=fun _ : Rail 1=>(0:ℝ)) (fun _=>1)
    (Eventually.of_forall fun S=>(railTail_sq_tame (hOn S)).1.aestronglyMeasurable)
    (Eventually.of_forall fun S=>Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),rail_tail_norm_sq (hOn S)]
      exact sub_le_self _ (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
    (integrable_const (1:ℝ))
    (Eventually.of_forall hpoint)
  simpa using hc

/-- Under any probability law on the actual one-site rails, in
particular the literal marked ring, a finite orthonormal clock
frame captures all but an arbitrarily small mean square tail. -/
theorem finite_rail_frame (ν : Measure (Rail 1)) [IsProbabilityMeasure ν]
    {ρ : ℝ} (hρ : 0<ρ) :
    ∃ k : ℕ, ∃ e : Fin k→ClockVector, Orthonormal ℝ e ∧
      (∫ x,‖tailRail e x‖^2 ∂ν)<ρ := by
  obtain ⟨W,b,_⟩ := exists_hilbertBasis (𝕜:=ℝ) (E:=ClockVector)
  obtain ⟨S,hS⟩ := (tail_integral_net ν b).eventually_lt_const hρ |>.exists
  let a := (Fintype.equivFin S).symm
  let e (k : Fin (Fintype.card S)) := b (a k)
  have h1 : Orthonormal ℝ (fun j : S=>b j) :=
    b.orthonormal.comp (fun j : S=>j.val) Subtype.val_injective
  have h2 : Orthonormal ℝ e := h1.comp a a.injective
  refine ⟨Fintype.card S,e,h2,?_⟩
  refine (?_ : (∫ x,‖tailRail e x‖^2 ∂ν) = ∫ x,‖tailRail (fun j : S=>b j) x‖^2 ∂ν) ▸ hS
  apply integral_congr_ae
  filter_upwards with x
  rw [rail_tail_norm_sq h2,rail_tail_norm_sq h1]
  congr 1
  exact Fintype.sum_equiv a _ _ (fun _=>rfl)

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.finite_rail_frame
