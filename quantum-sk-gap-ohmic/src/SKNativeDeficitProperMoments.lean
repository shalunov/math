module
public import SKNativeDeficitResolventStrip
public import SKNativeDeficitLorentz

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Deficit

def moment (μ : Measure ℝ) (p : ℕ) : ℝ := ∫ w,|w|^p ∂μ

private theorem real_axis_row {μ : Measure ℝ} (hp : ∀ᵐ w ∂μ, 0<w) (n : ℕ) :
    rowIndex n*axis μ (rowIndex n)=2*stripped μ 1 n := by
  unfold axis stripped
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hp] with w hw
  rw [pow_one,abs_of_pos hw]
  unfold stripFactor
  ring

private theorem proper_axis_row (σ : Measure ℝ) (n : ℕ) :
    rowIndex n*(∫ w,w^2/(w^2+rowIndex n) ∂σ)=stripped σ 2 n := by
  unfold stripped stripFactor
  rw [←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun w=>?_
  change rowIndex n*(w^2/(w^2+rowIndex n))=|w|^2*(rowIndex n/(w^2+rowIndex n))
  rw [sq_abs]
  ring

/-- The first three genuine weighted proper moments, recovered from the
matched Stieltjes identity by resolvent subtractions. This invokes no
moment bound on the proper measure and assumes no complete Bernstein
representation for the reciprocal. -/
theorem proper_moments_from_physical {μ σ : Measure ℝ} [IsFiniteMeasure σ]
    (hp : ∀ᵐ w ∂μ,0<w)
    (h1 : Integrable (fun w : ℝ=>|w|^1) μ)
    (h3 : Integrable (fun w : ℝ=>|w|^3) μ)
    (h5 : Integrable (fun w : ℝ=>|w|^5) μ)
    (hP : ∀ z : ℝ,0<z → (∫ w,w^2/(w^2+z) ∂σ)=axis μ z/(1+(axis μ z)^2)) :
    let M := 2*moment μ 1
    let N := 2*moment μ 3
    let P := 2*moment μ 5
    Integrable (fun w : ℝ=>|w|^2) σ ∧ moment σ 2=M ∧
      Integrable (fun w : ℝ=>|w|^4) σ ∧ moment σ 4=N ∧
      Integrable (fun w : ℝ=>|w|^6) σ ∧ moment σ 6=P-M^3 := by
  dsimp only
  let M := 2*moment μ 1
  let N := 2*moment μ 3
  let P := 2*moment μ 5
  let Z (n : ℕ) := rowIndex n
  let X (n : ℕ) := 2*stripped μ 1 n
  let Y (n : ℕ) := 2*stripped μ 3 n
  let W (n : ℕ) := 2*stripped μ 5 n
  let S (n : ℕ) := axis μ (Z n)
  let F (n : ℕ) := 1+(S n)^2
  have hX : Tendsto X atTop (𝓝 M) := (stripped_tendsto h1).const_mul 2
  have hY : Tendsto Y atTop (𝓝 N) := (stripped_tendsto h3).const_mul 2
  have hW : Tendsto W atTop (𝓝 P) := (stripped_tendsto h5).const_mul 2
  have hXS (n : ℕ) : Z n*S n=X n := real_axis_row hp n
  have hSY : Tendsto S atTop (𝓝 0) := by
    refine (hX.div_atTop rowIndex_infty).congr ?_
    intro n
    change X n/Z n=S n
    rw [←hXS n]
    exact mul_div_cancel_left₀ (S n) (show Z n≠0 from (rowIndex_pos n).ne')
  have hF : Tendsto F atTop (𝓝 1) := by
    have h := (hSY.pow 2).const_add 1
    simpa only [zero_pow (by decide : (2:ℕ)≠0),add_zero] using h
  have h₀ (n : ℕ) : stripped σ 2 n=X n/F n := by
    rw [←proper_axis_row σ n,hP _ (rowIndex_pos n)]
    change Z n*(S n/F n)=_
    rw [←mul_div_assoc,hXS]
  have hLX : Tendsto (stripped σ 2) atTop (𝓝 M) := by
    have h := hX.div hF one_ne_zero
    simp only [div_one] at h
    exact h.congr (fun n=>(h₀ n).symm)
  have hi₀ : Integrable (fun w : ℝ=>|w|^0) σ := by simpa only [pow_zero] using (integrable_const (1:ℝ))
  obtain ⟨hi₂,he₂⟩ := stripped_recovers_moment (stripped_next_integrable hi₀) hLX
  have h₁ (n : ℕ) : stripped σ 4 n=Y n+(X n)^2*S n/F n := by
    rw [←stripped_subtract hi₂,show (∫ w,|w|^2 ∂σ)=M from he₂,h₀]
    have hY' : Z n*(M-X n)=Y n := by
      have h := stripped_subtract h1 n
      change Z n*(moment μ 1-stripped μ 1 n)=stripped μ 3 n at h
      dsimp only [M,X,Y]
      linarith only [h]
    rw [←hY',←hXS n]
    have hFn : F n≠0 := (show 0<1+(S n)^2 by positivity).ne'
    unfold F at hFn ⊢
    field_simp [hFn]
    ring
  have hLY : Tendsto (stripped σ 4) atTop (𝓝 N) := by
    have h := hY.add (((hX.pow 2).mul hSY).div hF one_ne_zero)
    simp only [mul_zero,zero_div,add_zero] at h
    exact h.congr (fun n=>(h₁ n).symm)
  obtain ⟨hi₄,he₄⟩ := stripped_recovers_moment (stripped_next_integrable hi₂) hLY
  have h₂ (n : ℕ) : stripped σ 6 n=W n-(X n)^3/F n := by
    rw [←stripped_subtract hi₄,show (∫ w,|w|^4 ∂σ)=N from he₄,h₁]
    have hW' : Z n*(N-Y n)=W n := by
      have h := stripped_subtract h3 n
      change Z n*(moment μ 3-stripped μ 3 n)=stripped μ 5 n at h
      dsimp only [N,Y,W]
      linarith only [h]
    rw [←hW',←hXS n]
    ring
  have hLW : Tendsto (stripped σ 6) atTop (𝓝 (P-M^3)) := by
    have h := hW.sub ((hX.pow 3).div hF one_ne_zero)
    simp only [div_one] at h
    exact h.congr (fun n=>(h₂ n).symm)
  obtain ⟨hi₆,he₆⟩ := stripped_recovers_moment (stripped_next_integrable hi₄) hLW
  exact ⟨hi₂,he₂,hi₄,he₄,hi₆,he₆⟩

end SKCold.Deficit
end
#print axioms SKCold.Deficit.proper_moments_from_physical
