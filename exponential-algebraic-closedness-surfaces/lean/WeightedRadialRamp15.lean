module
public import WeightedShellCoercive15
public import WeightedFlatDirections15
public import Mathlib.Analysis.Calculus.Deriv.Slope
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Weighted15
theorem transition_slope_bound : ∃K:ℝ, 0<K ∧ ∀y:ℝ,0≤deriv Real.smoothTransition y ∧ deriv Real.smoothTransition y≤K := by
  have hc:=(@Real.smoothTransition.contDiff 1).continuous_deriv_one
  obtain ⟨M,hM⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image hc.continuousOn
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun y=>⟨Real.smoothTransition.monotone.deriv_nonneg,?_⟩⟩
  by_cases hy:y∈Set.Icc (0:ℝ) 1
  · exact (hM (Set.mem_image_of_mem _ hy)).trans (le_max_right ..)
  have zero:deriv Real.smoothTransition y=0:=by
    rcases lt_or_ge y 0 with neg|pos
    · have e:Real.smoothTransition =ᶠ[𝓝 y] (fun _=>0):=
        (eventually_lt_nhds neg).mono fun _ hz => Real.smoothTransition.zero_of_nonpos hz.le
      rw [e.deriv_eq];simp
    · have gt:1<y:=lt_of_not_ge fun le=>hy ⟨pos,le⟩
      have e:Real.smoothTransition =ᶠ[𝓝 y] (fun _=>1):=
        (eventually_gt_nhds gt).mono fun _ hz=> Real.smoothTransition.one_of_one_le hz.le
      rw [e.deriv_eq];simp
  rw [zero];exact zero_le_one.trans (le_max_left ..)

structure RadialRamp (β:ℝ) (j:ℕ) where
  a : ℝ→ℝ
  sm : ContDiff ℝ ∞ a
  floor : ∀y,2/β≤a y
  low : ∃y₀:ℝ, ∀y≤y₀,a y=2/β
  plateau : ∀y:ℝ,-(j:ℝ)≤y→a y=2/β+j
  slope : ∀y,0≤deriv a y ∧ deriv a y≤1/(4*(β+2))

theorem radial_ramp {β:ℝ} (bp:0<β) (j:ℕ) : Nonempty (RadialRamp β j) := by
  obtain ⟨K,kp,bnd⟩:=transition_slope_bound
  let W:ℝ:=1+4*(β+2)*(j:ℝ)*K
  have wp:0<W:=by dsimp [W];positivity
  let u:ℝ→ℝ:=fun y=>(y+j)/W+1
  let a:ℝ→ℝ:=fun y=>2/β+(j:ℝ)*Real.smoothTransition (u y)
  have smooth:ContDiff ℝ ∞ u:=by dsimp [u];fun_prop
  refine ⟨⟨a,?_,?_,?_,?_,?_⟩⟩
  · exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp smooth))
  · intro y;exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.smoothTransition.nonneg _))
  · refine ⟨-j-W,fun y hy=>?_⟩
    have neg:u y≤0:=by
      dsimp [u];have : (y+j)/W ≤ -1 :=(div_le_iff₀ wp).mpr (by linarith);linarith
    simp [a,Real.smoothTransition.zero_of_nonpos neg]
  · intro y hy
    have ge:1≤u y:=le_add_of_nonneg_left (div_nonneg (by linarith) wp.le)
    simp [a,Real.smoothTransition.one_of_one_le ge]
  · intro y
    have du:HasDerivAt u (1/W) y:=by
      simpa [u] using (((hasDerivAt_id y).add_const (j:ℝ)).div_const W).add_const 1
    have dt:HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u y)) (u y):=
      ((@Real.smoothTransition.contDiff 1).differentiable (by simp)).differentiableAt.hasDerivAt
    have da:HasDerivAt a ((j:ℝ)*(deriv Real.smoothTransition (u y)*(1/W))) y:=
      ((dt.comp y du).const_mul (j:ℝ)).const_add _
    rw [da.deriv]
    refine ⟨by positivity [(bnd (u y)).1],?_⟩
    have pos:0<4*(β+2):=by positivity
    have ub: ((j:ℝ)*deriv Real.smoothTransition (u y))*(4*(β+2)) ≤ W:=by
      calc
        _ ≤ ((j:ℝ)*K)*(4*(β+2)) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (bnd _).2 (Nat.cast_nonneg _)) pos.le
        _ ≤ W:=by dsimp [W];nlinarith
    apply (le_div_iff₀ pos).mpr
    field_simp [wp.ne'];nlinarith [ub]
end EAC.ResultI.Weighted15
end
