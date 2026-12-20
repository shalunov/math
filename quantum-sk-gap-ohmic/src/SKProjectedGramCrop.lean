module
public import SKProjectedWeakLaw
public import SKProjectionResidual

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory Finset
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {P I : Type} [MeasurableSpace P] [Fintype I]

private theorem gram_sum_bound (w : I→ℝ) :
    (∑ z : I×I, |w z.1*w z.2|) ≤ (Fintype.card I:ℝ)*∑ u,(w u)^2 := by
  have hp (z : I×I) : |w z.1*w z.2|≤(w z.1^2+w z.2^2)/2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|w z.1|-|w z.2|),sq_abs (w z.1),sq_abs (w z.2)]
  refine (Finset.sum_le_sum (fun z _=>hp z)).trans_eq ?_
  rw [← Finset.sum_div,Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

omit [MeasurableSpace P] in
private theorem gram_expand {n : ℕ} {φ : P→I→ℝ} (x : Fin n→P) (w : I→ℝ) :
    (n:ℝ)⁻¹*(∑ i,(∑ u,φ (x i) u*w u)^2) =
      ∑ z : I×I,(w z.1*w z.2)*siteAverage (fun y=>φ y z.1*φ y z.2) x := by
  have e (i : Fin n) : (∑ u,φ (x i) u*w u)^2 =
        ∑ z : I×I,(w z.1*w z.2)*(φ (x i) z.1*φ (x i) z.2) := by
    rw [pow_two,Finset.sum_mul,Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun u _=>Finset.sum_congr rfl (fun v _=>by ring))
  simp only [e,siteAverage,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun z _=>Finset.sum_congr rfl (fun i _=>by ring))

private theorem gram_pop_expand (ν : Measure P) [IsProbabilityMeasure ν]
    {φ : P→I→ℝ} (hφ : Measurable φ) (hc : ∀ y j,|φ y j|≤1) (w : I→ℝ) :
    (∫ y,(∑ u,φ y u*w u)^2 ∂ν) =
      ∑ z : I×I,(w z.1*w z.2)*(∫ y,φ y z.1*φ y z.2 ∂ν) := by
  have hh (u : I) : Tame (fun y => φ y u) :=
    ⟨(measurable_pi_apply u).comp hφ,1,fun p=>hc p u⟩
  have e (y : P) : (∑ u,φ y u*w u)^2 =
      ∑ z : I×I,(w z.1*w z.2)*(φ y z.1*φ y z.2) := by
    rw [pow_two,Finset.sum_mul,Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun u _=>Finset.sum_congr rfl (fun v _=>by ring))
  simp_rw [e]
  have hi (z : I×I) : Integrable (fun y=>(w z.1*w z.2)*(φ y z.1*φ y z.2)) ν :=
    tame_int (tame_mul (tame_const _) (tame_mul (hh _) (hh _)))
  rw [integral_finsetSum _ (fun z _=>hi z)]
  simp_rw [integral_const_mul]

/-- A fixed finite frame with population Gram cap d gives, together
with a tame small-mean squared tail, a half-probability empirical
crop satisfying the strictly larger Gram cap D. -/
theorem gram_and_tail_crop (ν : Measure P) [IsProbabilityMeasure ν]
    {φ : P→I→ℝ} (hφ : Measurable φ) (hc : ∀ y j,|φ y j|≤1)
    {d D ρ : ℝ} (hD : d<D) {tail : P→ℝ} (ht : Tame tail)
    (hρ : (∫ x,tail x ∂ν)<ρ)
    (hd : ∀ w : I→ℝ,(∫ y,(∑ u,φ y u*w u)^2 ∂ν)≤d*(∑ u,w u^2)) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n→P), MeasurableSet S ∧
      1/2≤(iidPaths ν n).real S ∧
      ∀ x∈S,siteAverage tail x ≤ ρ ∧
        ∀ w : I→ℝ,(∑ i,(∑ u,φ (x i) u*w u)^2)≤(n:ℝ)*D*(∑ u,w u^2) := by
  let g (j : Option (I×I)) (x : P) := match j with
    | none => tail x
    | some z => φ x z.1*φ x z.2
  let η := (D-d)/((Fintype.card I:ℝ)+1)
  have hη : 0<η := div_pos (sub_pos.mpr hD) (by positivity)
  let δ (j : Option (I×I)) := match j with
    | none => ρ-(∫ x,tail x ∂ν)
    | some _ => η
  have hδ (j : Option (I×I)) : 0<δ j := by
    cases j
    · exact sub_pos.mpr hρ
    · exact hη
  have hg (j : Option (I×I)) : Tame (g j) := by
    cases j with
    | none => exact ht
    | some z =>
      exact tame_mul ⟨(measurable_pi_apply z.1).comp hφ,1,fun p=>hc p z.1⟩
        ⟨(measurable_pi_apply z.2).comp hφ,1,fun p=>hc p z.2⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),finite_siteAverage_crop ν g hg δ hδ] with n hn hS
  obtain ⟨S,hSm,hSp,hx⟩ := hS
  refine ⟨S,hSm,hSp,?_⟩
  intro x hm
  constructor
  · have hh := lt_of_abs_lt (hx x hm none)
    change siteAverage tail x-(∫ z,tail z ∂ν) < ρ-(∫ z,tail z ∂ν) at hh
    linarith only [hh]
  · intro w
    have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have hzm (z : I×I) : |siteAverage (fun y=>φ y z.1*φ y z.2) x-
        (∫ y,φ y z.1*φ y z.2 ∂ν)| ≤ η := (hx x hm (some z)).le
    have hgaps (z : I×I) :
        (w z.1*w z.2)*siteAverage (fun y=>φ y z.1*φ y z.2) x -
          (w z.1*w z.2)*(∫ y,φ y z.1*φ y z.2 ∂ν) ≤ η*|w z.1*w z.2| := by
      rw [← mul_sub,mul_comm η]
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hzm z) (abs_nonneg _)))
    have hgap := Finset.sum_le_sum (s:=Finset.univ) (fun z _=>hgaps z)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← gram_expand,← gram_pop_expand ν hφ hc] at hgap
    have hb := mul_le_mul_of_nonneg_left (gram_sum_bound w) hη.le
    have he : η*(Fintype.card I:ℝ)≤D-d := by
      simp only [η,div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [sub_pos.mpr hD]
    have he' := mul_le_mul_of_nonneg_right he (Finset.sum_nonneg (fun _ _=>sq_nonneg _):0≤∑ u,w u^2)
    have hh : (n:ℝ)⁻¹*(∑ i,(∑ u,φ (x i) u*w u)^2)≤D*(∑ u,w u^2) := by
      rw [← mul_assoc] at hb
      linarith only [hd w,hgap,hb,he']
    rwa [← div_eq_inv_mul,div_le_iff₀ hn',mul_comm _ (n:ℝ),← mul_assoc] at hh

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.gram_and_tail_crop
