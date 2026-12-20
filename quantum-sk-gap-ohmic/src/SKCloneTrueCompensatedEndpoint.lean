module
public import SKCloneRestrictedPressure

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {P Q I J : Type} [MeasurableSpace P] [MeasurableSpace Q] [Fintype I] [Fintype J]
  {μ : Measure P} {ν : Measure Q} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem clone_raw_exact_factor {b : P→ℝ} {c : Q→ℝ} {F : I→P→ℝ} {Y : J→Q→ℝ}
    (hb : Tame b) (hc : Tame c) (hF : ∀ i,Tame (F i)) (hY : ∀ j,Tame (Y j)) :
    cloneRawValue (μ.prod ν) (pairMark b c) (pairField F Y) =
      cloneRawValue μ b F + cloneRawValue ν c Y := by
  simp only [clone_raw_wick]
  have e : (fun p=>pairMark b c p + cloneHalfSelf (pairField F Y) p) =
      pairMark (fun x=>b x+cloneHalfSelf F x) (fun y=>c y+cloneHalfSelf Y y) := by
    funext x
    simp only [pairMark,cloneHalfSelf,cloneGaussianCov,Fintype.sum_sum_type,pairField,
      Sum.elim_inl,Sum.elim_inr]
    ring
  rw [e]
  exact wick_product (tame_add hb (clone_half_self_tame hF)) hF
    (tame_add hc (clone_half_self_tame hY)) hY

variable {n : ℕ} {R W L : Type} [Fintype R] [Fintype W] [MeasurableSpace L]
  {Γ β : ℝ}

/-- At the exact physical endpoint, the true constrained original
group log partition and independent comparison compensation are
additive. The positive prior mass cannot be dropped because it
is part of the unnormalized physical restricted partition. -/
theorem clone_true_compensated_restricted_endpoint (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (ν : Measure L) [IsProbabilityMeasure ν] (Y : J→L→ℝ)
    (hY : ∀ j,Tame (Y j))
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    let μ := cloneExactGroupPrior (n:=n) Γ β D ε
    let b := cloneRestrictedTest (n:=n) β θ D ε r
    let F := cloneActualGroupLoad β
      (fun p : cloneExactGroupWindow (n:=n) β D ε × L=>p.1.1) Prod.snd Y
    Real.log ((cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal) +
      cloneRawValue (μ.prod ν) (fun p=>b p.1) F =
      (n:ℝ)*(∫ g,cloneRestrictedSamplePressure Γ β θ D ε r g ∂disorder n) +
        cloneRawValue ν 0 Y := by
  intro μ b F
  have hμ : IsProbabilityMeasure μ := clone_exact_group_prior_prob hΓ hβ D ε hE
  have hb : Tame b := clone_restricted_test_tame hn β θ D ε r
  have hF := clone_restricted_load_tame (n:=n) β D ε
  have hprod : F=pairField (cloneRestrictedLoad β D ε) Y := by
    funext j p
    cases j <;> rfl
  rw [hprod,show (fun p : cloneExactGroupWindow (n:=n) β D ε × L=>b p.1)=
    pairMark b 0 from by funext p; simp [pairMark],
    clone_raw_exact_factor (μ:=μ) (ν:=ν) (b:=b) (c:=0) hb (tame_const (0:ℝ)) hF hY]
  let c := Real.log ((cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal)
  have hi : Integrable (gLog μ b (cloneRestrictedLoad β D ε) 1 0) (disorder n) := g_log_int (μ:=μ) hb hF 1 0
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  change c + (cloneRawValue μ b (cloneRestrictedLoad β D ε) + cloneRawValue ν 0 Y) = _
  rw [show (fun g=>cloneRestrictedSamplePressure Γ β θ D ε r g) =
    (fun g=>(c+gLog μ b (cloneRestrictedLoad β D ε) 1 0 g)/(n:ℝ)) from rfl,
    integral_div,integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    mul_comm (n:ℝ),div_mul_cancel₀ _ hn']
  unfold cloneRawValue gValue
  rw [show disorder n = white (Bond n) from rfl]
  ring

end SK
end
end
#print axioms SK.clone_true_compensated_restricted_endpoint
