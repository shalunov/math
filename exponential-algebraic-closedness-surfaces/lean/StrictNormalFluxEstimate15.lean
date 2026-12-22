module
public import StrictCornerHeight15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MeasureTheory
namespace EAC.ResultI.StrictCone
variable {d n r : ℕ}

theorem normalized_coefficient_bounded (P : Matrix (Fin r) (Fin n) ℂ) (C : Rows n d)
    (u : Fin n → Vec d → ℂ) (σ : Fin r → Fin d)
    (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝 (0 : Vec d), Torus t →
      (∏ a, ‖t (σ a)‖) * ‖invariantForm P (chartMonomial C u) t (fun a => axis (σ a))‖ ≤ K := by
  let J (t : Vec d) := ((P * cornerJac C u t).submatrix id σ).det
  have c : ContinuousAt J 0 := normalized_coefficient_continuous P C u σ an nz
  have uan := eventually_all.mpr fun i => (an i).eventually_analyticAt
  have unz := eventually_all.mpr fun i => (an i).continuousAt.tendsto.eventually_ne (nz i)
  refine ⟨‖J 0‖+1,by positivity,?_⟩
  filter_upwards [uan,unz,c.norm.eventually_lt continuousAt_const (show ‖J 0‖ < ‖J 0‖+1 by linarith)]
    with t ha hu hb ht
  have eq := congrArg norm (normalized_coefficient P C u σ t ht ha hu)
  rw [norm_mul,norm_prod] at eq
  exact eq.trans_le hb.le

theorem actual_coefficient_bounded (P : Matrix (Fin d) (Fin n) ℂ) (C : Rows n d)
    (u : Fin n → Vec d → ℂ) (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0)
    (zero : ∀ᶠ z in 𝓝 (0:Vec d), ∀ j, z j=0 →
      (∀ k, k ≠ j → z k ≠ 0) → normedVolume P C u z = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 (0:Vec d), Torus z →
      ‖invariantForm P (chartMonomial C u) z axis‖ ≤ K := by
  obtain ⟨M,m⟩ := unnormalizedVolume_bounded P C u an nz Finset.univ
    (zero.mono fun z h j _ => h j)
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  have uan := eventually_all.mpr fun i => (an i).eventually_analyticAt
  have unz := eventually_all.mpr fun i => (an i).continuousAt.tendsto.eventually_ne (nz i)
  filter_upwards [m,uan,unz] with z hz ha hu ht
  have eq := normalized_coefficient P C u id z ht ha hu
  change (∏ j, z j) * invariantForm P (chartMonomial C u) z axis = (P * cornerJac C u z).det at eq
  have he : normedVolume P C u z / (∏ j, z j) = invariantForm P (chartMonomial C u) z axis := by
    apply (div_eq_iff (Finset.prod_ne_zero_iff.mpr fun j _ => ht j)).mpr
    exact (mul_comm _ _).trans eq |>.symm
  rw [← he]
  exact (hz (fun j _ => ht j)).trans (le_max_right _ _)

/-- The normal-flux pole really cancels in the omitted coordinate, rather
than being postulated as an integration bound. -/
theorem cofactorFlux_corner_bound (P : Matrix (Fin (d+1)) (Fin n) ℂ)
    (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ)
    (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0)
    (zero : ∀ᶠ z in 𝓝 (0:Vec (d+1)), ∀ j, z j=0 →
      (∀ k, k ≠ j → z k ≠ 0) → normedVolume P C u z = 0) (j : Fin (d+1)):
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 (0:Vec (d+1)), Torus z →
      (∏ a, ‖z (j.succAbove a)‖) * ‖cofactorFlux P (chartMonomial C u) axis j z‖ ≤
        K * logProduct z := by
  obtain ⟨H,hp,h⟩ := chart_height_bound (P 0) C u an nz
  obtain ⟨A,ap,a⟩ := normalized_coefficient_bounded (fun b i => P b.succ i) C u j.succAbove an nz
  obtain ⟨F,fp,f⟩ := actual_coefficient_bounded P C u an nz zero
  refine ⟨H*A*F,by positivity,?_⟩
  filter_upwards [h,a,f] with z hz az fz tor
  rw [cofactorFlux,norm_mul,norm_mul,Complex.norm_conj]
  have lpos : 0 ≤ logProduct z := zero_le_one.trans (logProduct_one z)
  rw [show j.removeNth axis = (fun a => axis (j.succAbove a)) from rfl]
  have e := mul_le_mul (mul_le_mul (hz tor) (az tor)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
    (mul_nonneg hp (zero_le_one.trans (logProduct_one z)))) (fz tor) (norm_nonneg _) (by positivity)
  convert e using 1 <;> ring

end EAC.ResultI.StrictCone
end
