module
public import SKCloneRestrictedPressure

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n : ℕ} {R L I : Type} [Fintype R] [Fintype I] [MeasurableSpace L]
  {Γ β : ℝ}

/-- The unnormalization of the actual positive-prior overlap
window and removal of the literal restriction. This does not
replace the constrained physical law by product factorization;
it compares its original unnormalized partition to the true
unrestricted partition before factorization. -/
theorem clone_remove_true_constraint (hΓ : 0≤Γ) (hβ : 0<β)
    (D : R×R→Kern) (ε : ℝ)
    (ν : Measure L) [IsProbabilityMeasure ν] {b : (R→History n)×L→ℝ}
    {F : I→(R→History n)×L→ℝ} (hb : Tame b) (hF : ∀ i,Tame (F i))
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    let μ := cloneExactGroupPrior (n:=n) Γ β D ε
    let μ₀ := cloneFreeGroup n R Γ β
    let incl := fun p : cloneExactGroupWindow (n:=n) β D ε × L=>(p.1.1,p.2)
    Real.log ((μ₀ (cloneExactGroupWindow β D ε)).toReal)+
      cloneRawValue (μ.prod ν) (fun p=>b (incl p)) (fun j p=>F j (incl p)) ≤
      cloneRawValue (μ₀.prod ν) b F := by
  intro μ μ₀ incl
  have := free_prob hΓ hβ n
  have hμ : IsProbabilityMeasure μ := clone_exact_group_prior_prob hΓ hβ D ε hE
  have hμ₀ : IsProbabilityMeasure μ₀ := by dsimp [μ₀,cloneFreeGroup];infer_instance
  let E := cloneExactGroupWindow (n:=n) β D ε
  let M := (μ₀ E).toReal
  have hM : 0<M := ENNReal.toReal_pos hE (measure_ne_top _ _)
  let b' := fun p=>b (incl p)
  let F' := fun j p=>F j (incl p)
  have hm : Measurable incl :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hb' : Tame b' := pair_tame hb hm
  have hF' (j : I) : Tame (F' j) := pair_tame (hF j) hm
  have h (g : I→ℝ) :
      Real.log M+gLog (μ.prod ν) b' F' 1 0 g≤gLog (μ₀.prod ν) b F 1 0 g := by
    let V := gScore b F 1 0 g
    let f (p : R→History n) := ∫ l,Real.exp (V (p,l)) ∂ν
    have hV : Tame V := score_tame hb hF 1 0 g
    have hV' : Tame (fun p=>V (incl p)) := pair_tame hV hm
    have hi : Integrable (fun p=>Real.exp (V p)) (μ₀.prod ν) :=
      tame_int (tame_exp hV)
    have hi' : Integrable (fun p=>Real.exp (V (incl p))) (μ.prod ν) :=
      tame_int (tame_exp hV')
    have e : expoZ (μ.prod ν) (gScore b' F' 1 0 g) =
      M⁻¹*∫ p in E,f p ∂μ₀ := by
      change (∫ p : E×L,Real.exp (V (incl p)) ∂μ.prod ν)=_
      rw [integral_prod _ hi']
      exact clone_exact_group_prior_integral Γ β D ε f
    have e₀ : expoZ (μ₀.prod ν) V = ∫ p,f p ∂μ₀ := integral_prod _ hi
    have hpos : 0<expoZ (μ.prod ν) (gScore b' F' 1 0 g) :=
      expo_pos (score_tame hb' hF' 1 0 g)
    have hbnd : (∫ p in E,f p ∂μ₀)≤∫ p,f p ∂μ₀ :=
      setIntegral_le_integral hi.integral_prod_left (ae_of_all _ fun p=>integral_nonneg (fun _=>(Real.exp_pos _).le))
    unfold gLog
    rw [← Real.log_mul hM.ne' hpos.ne']
    apply Real.log_le_log (mul_pos hM hpos)
    change M*expoZ (μ.prod ν) (gScore b' F' 1 0 g)≤expoZ (μ₀.prod ν) V
    rw [e,e₀,← mul_assoc,mul_inv_cancel₀ hM.ne',one_mul]
    exact hbnd
  change Real.log M+cloneRawValue (μ.prod ν) b' F'≤cloneRawValue (μ₀.prod ν) b F
  unfold cloneRawValue gValue
  rw [← show (∫ _ : I→ℝ,Real.log M ∂white I)=Real.log M from by simp,
    ← integral_add (integrable_const _) (g_log_int hb' hF' 1 0)]
  exact integral_mono ((integrable_const _).add (g_log_int hb' hF' 1 0)) (g_log_int hb hF 1 0) h

end SK
end
end
#print axioms SK.clone_remove_true_constraint
