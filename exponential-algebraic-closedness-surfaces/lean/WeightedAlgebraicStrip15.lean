module
public import WeightedProjectedDegree15
public import WeightedPolynomialNull15
public import WeightedStripBox15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Function ENNReal NNReal
namespace EAC.ResultI.Weighted15

theorem polynomial_projection_smooth {e n:ℕ} {Ω:Set (Vec e)} {χ:Vec e→Vec n}
    (sm:ContDiffOn ℝ 1 χ Ω) (p:MvPolynomial (Fin n) ℂ):
    ContDiffOn ℝ 1 (fun v=>eval (χ v) p) Ω:=by
  apply p.induction_on (fun k=>?_) (fun a b ha hb=>?_) fun a i ha=>?_
  · simp [contDiffOn_const]
  · simp only [map_add];exact ha.add hb
  · simp only [map_mul,eval_X]
    exact ha.mul ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>ℂ) i).contDiff.contDiffOn.comp sm (fun _ _=>Set.mem_univ _))

/-- Uniform ε^d strip mass for each full coordinate projection of an algebraic
graph in *any actual injective chart*. The constant is fixed by the variety and
projection before the chart, strip width, and measurable region are chosen. -/
theorem algebraic_strip_jacobian {n e:ℕ} (S:Set (Vec n)) (pr:ClosedPrime S) (dim:¬AtLeast S id (e+1))
    (p:Fin e→MvPolynomial (Fin n) ℂ):
    ∃D:ℕ,∀(Ω s:Set (Vec e)) (χ:Vec e→Vec n),IsOpen Ω→MeasurableSet s→s⊆Ω→
      ContDiffOn ℝ 1 χ Ω→InjOn χ s→MapsTo χ s S→
      ∀(K:Finset (Fin e)) (R C ε:ℝ),0≤C→
      let F:=fun v j=>eval (χ v) (p j)
      MapsTo F s (stripBox K R C ε)→
      (∫⁻v in s,ENNReal.ofReal |(fderiv ℝ F v).det|)≤D*stripBoxConst K R C*(ENNReal.ofReal ε)^K.card:=by
  classical
  obtain ⟨G,D,gn,good⟩:=generic_fibre_bound S pr dim p
  refine ⟨D,?_⟩
  intro Ω s χ os ms sub sm inj hit K R C ε cp F fb
  have H:ContDiffOn ℝ 1 F Ω:=contDiffOn_pi.mpr fun i=>polynomial_projection_smooth sm (p i)
  have aa:∀ᵐy:Vec e,eval y G≠0:=generic_polynomial_ae e (fun _=>volume) G gn
  have fib:∀ᵐ y:Vec e,(s∩F ⁻¹' {y}).encard≤D:=by
    apply aa.mono;intro y hy
    have subset:MapsTo χ (s∩F ⁻¹' {y}) (S∩(fun x j=>eval x (p j)) ⁻¹' {y}):=
      fun x hx=>⟨hit hx.1,hx.2⟩
    exact (Set.encard_le_encard_of_injOn subset (inj.mono inter_subset_left)).trans (good y hy)
  have b:=finite_sheet_area (X:=Vec e) (volume:Measure (Vec e)) F Ω s (stripBox K R C ε)
    os ms sub (stripBox_meas ..) H fb D fib
  rw [stripBox_volume _ _ cp,←mul_assoc] at b;exact b
end EAC.ResultI.Weighted15
end
