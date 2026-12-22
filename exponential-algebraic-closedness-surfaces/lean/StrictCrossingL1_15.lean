module
public import StrictProductMeasure15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Measure
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

theorem torus_isOpen (d : ℕ) : IsOpen {x : Vec d | Torus x} := by
  change IsOpen {x : Vec d | ∀ j, x j ≠ 0}
  rw [show {x : Vec d | ∀ j, x j ≠ 0} = ⋂ j, {x : Vec d | x j ≠ 0} by ext x; simp]
  exact isOpen_iInter_of_finite (fun j => isOpen_ne_fun (continuous_apply j) continuous_const)

theorem unitPoly_open (d : ℕ) : IsOpen (unitPoly d) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_ball)

theorem majorant_pos (t : Vec d) : 0 ≤ crossingMajorant t :=
  Finset.prod_nonneg (fun _ _ => simpleLogPole_nonneg _)

theorem majorant_ge_one {t : Vec d} (ht : Torus t) (hu : t ∈ unitPoly d) :
    1 ≤ crossingMajorant t := by
  apply Finset.one_le_prod₀
  intro i _
  have q : ‖t i‖ < 1 := by simpa [mem_ball,dist_zero_right] using hu i (Set.mem_univ i)
  unfold simpleLogPole
  rw [one_le_div (norm_pos_iff.mpr (ht i))]
  linarith [abs_nonneg (Real.log ‖t i‖)]

/-- Local L¹ extension across the toric boundary, where even measurability of
the chosen representative on the null coordinate hyperplanes is immaterial. -/
theorem local_weighted_L1 {U : Set (Vec d)} (sub : U ⊆ unitPoly d) (p f : Vec d → ℂ)
    (pc : Continuous p) (supp : HasCompactSupport p) (inside : tsupport p ⊆ U) {M : ℝ}
    (mf : ∀ x ∈ U, Torus x → ContinuousAt f x)
    (major : ∀ x ∈ U, Torus x → ‖f x‖ ≤ M * crossingMajorant x) :
    Integrable (fun x => p x * f x) := by
  have ci : ContinuousOn (fun x => p x * f x) {x : Vec d | Torus x} := by
    intro x hx
    by_cases h : x ∈ tsupport p
    · exact (pc.continuousAt.mul (mf x (inside h) hx)).continuousWithinAt
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      rw [show p y=0 from hy,zero_mul]
  have aes := ci.aestronglyMeasurable (μ:=volume) (torus_isOpen d).measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (s:={x : Vec d | Torus x}) (ae_torus d)] at aes
  obtain ⟨N,np⟩ := supp.exists_bound_of_continuousOn pc.continuousOn
  have maj := crossingMajorant_integrable d
  rw [tangential_restrict] at maj
  have bg : Integrable ((unitPoly d).indicator fun x => (max 0 N * max 0 M) * crossingMajorant x) :=
    (integrable_indicator_iff (unitPoly_open d).measurableSet).mpr (maj.const_mul _)
  apply bg.mono' aes
  filter_upwards [ae_torus d] with x ht
  by_cases h : x ∈ tsupport p
  · rw [Set.indicator_of_mem (sub (inside h)),norm_mul,mul_assoc]
    exact mul_le_mul ((np x h).trans (le_max_right _ _))
      ((major x (inside h) ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (majorant_pos x)))
      (norm_nonneg _) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport h,zero_mul,norm_zero]
    exact Set.indicator_nonneg (fun y _ => mul_nonneg (by positivity) (majorant_pos y)) _

/-- A sufficiently small actual coordinate neighborhood controls all normal
cofactors, along with the full mass. -/
theorem crossing_L1_neighborhood (P : Matrix (Fin (d+1)) (Fin n) ℂ) (C : Rows n (d+1))
    (u : Fin n → Vec (d+1) → ℂ) (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0)
    (zero : ∀ᶠ z in 𝓝 (0:Vec (d+1)), ∀ j, z j=0 →
      (∀ k, k ≠ j → z k ≠ 0) → normedVolume P C u z = 0) :
    ∃ U ∈ 𝓝 (0:Vec (d+1)), U ⊆ unitPoly (d+1) ∧
      (∀ x ∈ U, Torus x → ∀ i, AnalyticAt ℂ (chartMonomial C u i) x ∧ chartMonomial C u i x ≠ 0) ∧
      ∀ p : Vec (d+1) → ℂ, Continuous p → HasCompactSupport p → tsupport p ⊆ U →
       Integrable (fun x => p x * (‖invariantForm P (chartMonomial C u) x axis‖^2 : ℝ)) ∧
       ∀ j, Integrable (fun x => p x * cofactorFlux P (chartMonomial C u) axis j x) := by
  obtain ⟨F,fp,bf⟩ := actual_coefficient_bounded P C u an nz zero
  choose A ap ba using cofactorFlux_corner_bound P C u an nz zero
  have an' := eventually_all.mpr fun i => (an i).eventually_analyticAt
  have nz' := eventually_all.mpr fun i => (an i).continuousAt.tendsto.eventually_ne (nz i)
  have q : unitPoly (d+1) ∈ 𝓝 0 := (unitPoly_open _).mem_nhds (fun i _ => by simp)
  let U := {x : Vec (d+1) | x ∈ unitPoly (d+1) ∧ (∀ i, AnalyticAt ℂ (u i) x) ∧ (∀ i, u i x ≠ 0) ∧
    (Torus x → ‖invariantForm P (chartMonomial C u) x axis‖ ≤ F) ∧ ∀ j, Torus x →
      (∏ a, ‖x (j.succAbove a)‖)*‖cofactorFlux P (chartMonomial C u) axis j x‖ ≤ A j * logProduct x}
  have mem : U ∈ 𝓝 0 := (show ∀ᶠ x in 𝓝 (0:Vec (d+1)), x ∈ unitPoly (d+1) from q).and (an'.and (nz'.and (bf.and (eventually_all.mpr ba))))
  have uc {x} (hx : x ∈ U) ht (i) : AnalyticAt ℂ (chartMonomial C u i) x ∧ chartMonomial C u i x ≠ 0 :=
    ⟨chartMonomial_analytic C u x ht hx.2.1 i,mul_ne_zero (hx.2.2.1 i) (mon_torus C ht i)⟩
  refine ⟨U,mem,fun x hx => hx.1, fun _ hx ht i => uc hx ht i,?_⟩
  intro p pc ps pi
  constructor
  · apply local_weighted_L1 (fun x hx => hx.1) p _ pc ps pi (M:=F^2)
    · intro x hx ht
      exact Complex.ofRealCLM.continuous.continuousAt.comp ((analytic_log_coefficient P (chartMonomial C u) _
        x (fun i => (uc hx ht i).1) (fun i => (uc hx ht i).2)).continuousAt.norm.pow 2)
    · intro x hx ht
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hx.2.2.2.1 ht) _).trans
        (le_mul_of_one_le_right (sq_nonneg _) (majorant_ge_one ht hx.1))
  · intro j
    apply local_weighted_L1 (fun x hx => hx.1) p _ pc ps pi (M:=A j)
    · intro x hx ht
      exact (analytic_cofactor_flux P (chartMonomial C u) axis j x
        (fun i => (uc hx ht i).1) (fun i => (uc hx ht i).2)).continuousAt
    · intro x hx ht
      have h := hx.2.2.2.2 j ht
      have pos := Finset.prod_pos (s:=Finset.univ) (fun a _ => norm_pos_iff.mpr (ht (j.succAbove a)))
      have hp := norm_pos_iff.mpr (ht j)
      have le : ‖x j‖ ≤ 1 := le_of_lt (by simpa [mem_ball,dist_zero_right] using hx.1 j (Set.mem_univ j))
      have prod : (∏ i, ‖x i‖) = ‖x j‖ * ∏ a, ‖x (j.succAbove a)‖ := j.prod_univ_succAbove _
      rw [crossingMajorant_eq,← mul_div_assoc,le_div_iff₀ (Finset.prod_pos fun i _ => norm_pos_iff.mpr (ht i)),prod]
      calc
        _ ≤ ‖cofactorFlux P (chartMonomial C u) axis j x‖ * (1 * ∏ a, ‖x (j.succAbove a)‖) := by gcongr
        _ ≤ _ := by simpa [mul_comm] using h

end EAC.ResultI.StrictCone
end
