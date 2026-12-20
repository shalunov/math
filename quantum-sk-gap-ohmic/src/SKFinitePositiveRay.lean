module
public import SKFiniteIsingSigned
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
open MeasureTheory Finset Set ProbabilityTheory Filter Topology
open scoped Classical
namespace SK
namespace ProjectedOverlap

private theorem ray_quadratic {f g h : ℝ→ℝ} {v : ℝ}
    (hf : ∀ t,HasDerivAt f (g t) t) (hg : ∀ t,HasDerivAt g (h t) t)
    (hh : ∀ t∈Icc (0:ℝ) 1,h t≤v) : f 1 ≤ f 0 + g 0 + v/2 := by
  let G (t : ℝ) := v*t-g t
  have hG (t : ℝ) : HasDerivAt G (v-h t) t := by
    change HasDerivAt ((fun y : ℝ=>v*y)-g) (v-h t) t
    have hh := ((hasDerivAt_id t).const_mul v).sub (hg t)
    rwa [mul_one] at hh
  have hmG : MonotoneOn G (Icc (0:ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _=>(hG t).continuousAt.continuousWithinAt)
      (fun t _=>(hG t).hasDerivWithinAt)
      (fun t ht=>sub_nonneg.mpr (hh t (interior_subset ht)))
  have lin (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : g t≤g 0+v*t := by
    have hx := hmG (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num) ht ht.1
    unfold G at hx
    linarith only [hx]
  let F (t : ℝ) := (v/2)*t^2+g 0*t-f t
  have hF (t : ℝ) : HasDerivAt F (v*t+g 0-g t) t := by
    have hp := ((hasDerivAt_id t).pow 2).const_mul (v/2)
    have hl := (hasDerivAt_id t).const_mul (g 0)
    have hh := (hp.add hl).sub (hf t)
    simp only [id_eq,mul_one] at hh
    rw [show v*t+g 0-g t = (v/2*(2*t^(2-1))+g 0)-g t by ring]
    exact hh
  have hmF : MonotoneOn F (Icc (0:ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _=>(hF t).continuousAt.continuousWithinAt)
      (fun t _=>(hF t).hasDerivWithinAt)
      (fun t ht=>sub_nonneg.mpr (by linarith only [lin t (interior_subset ht)]))
  have hx := hmF (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num) (by norm_num)
  unfold F at hx
  nlinarith only [hx]

variable {Ω : Type} [Fintype Ω]

/-- The finite positive-field exponential tilt moments. The input
mass is the normalized zero-field law; each ray uses its actual tilt. -/
def rayMoment (p X : Ω→ℝ) (k : ℕ) (t : ℝ) :=
  ∑ ω,p ω*X ω^k*Real.exp (t*X ω)

theorem rayMoment_deriv (p X : Ω→ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (rayMoment p X k) (rayMoment p X (k+1) t) t := by
  unfold rayMoment
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_id t).mul_const (X i)).exp).const_mul (p i*X i^k)
  simp only [id_eq,one_mul] at h
  rw [show p i*X i^(k+1)*Real.exp (t*X i) = p i*X i^k*(Real.exp (t*X i)*X i) by rw [pow_succ];ring]
  exact h

/-- The one-dimensional exact ray computation: a normalized,
centered finite zero-field law plus a bound on the true tilted
variance along the positive ray gives the quadratic MGF. -/
theorem finite_ray_MGF (p X : Ω→ℝ) (hp : ∀ ω,0≤p ω) (hn : ∑ ω,p ω = 1)
    (hcenter : ∑ ω,p ω*X ω = 0) {v : ℝ}
    (hvar : ∀ t∈Icc (0:ℝ) 1,rayMoment p X 2 t/rayMoment p X 0 t -
      (rayMoment p X 1 t/rayMoment p X 0 t)^2≤v) :
    (∑ ω,p ω*Real.exp (X ω))≤Real.exp (v/2) := by
  let Z := rayMoment p X 0
  let U := rayMoment p X 1
  let V := rayMoment p X 2
  have hZ (t : ℝ) : 0<Z t := by
    have hex : ∃ ω,0<p ω := by
      by_contra! hh
      have e (ω : Ω) : p ω=0 := le_antisymm (hh ω) (hp ω)
      simp [e] at hn
    obtain ⟨ω,hω⟩ := hex
    unfold Z rayMoment
    simp only [pow_zero,mul_one]
    exact Finset.sum_pos' (fun i _=>mul_nonneg (hp i) (Real.exp_nonneg _))
      ⟨ω,Finset.mem_univ _,mul_pos hω (Real.exp_pos _)⟩
  let f t := Real.log (Z t)
  let g t := U t/Z t
  let H t := V t/Z t-(U t/Z t)^2
  have hf (t : ℝ) : HasDerivAt f (g t) t :=
    (rayMoment_deriv p X 0 t).log (hZ t).ne'
  have hg (t : ℝ) : HasDerivAt g (H t) t := by
    have hh := (rayMoment_deriv p X 1 t).div (rayMoment_deriv p X 0 t) (hZ t).ne'
    rw [show H t = (V t*Z t-U t*U t)/(Z t)^2 by
      unfold H;field_simp [(hZ t).ne']]
    exact hh
  have hz0 : Z 0=1 := by simpa [Z,rayMoment] using hn
  have hu0 : U 0=0 := by simpa [U,rayMoment] using hcenter
  have hQ := ray_quadratic hf hg hvar
  have h1 : f 1≤v/2 := by simpa [f,g,hz0,hu0] using hQ
  have hE := Real.exp_le_exp.mpr h1
  rwa [show f 1 = Real.log (Z 1) from rfl,Real.exp_log (hZ 1),
    show Z 1 = ∑ ω,p ω*Real.exp (X ω) by simp [Z,rayMoment]] at hE

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.rayMoment_deriv
#print axioms SK.ProjectedOverlap.finite_ray_MGF
