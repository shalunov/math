import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-! Total change of a continuous angle along a path avoiding zero.
A family of paths need not admit a common lift of its initial directions.
Subtracting those directions modulo 2π before lifting gives a continuous
real change of argument even for arbitrary parameter spaces. -/

namespace PlanarHost
open Real
open scoped Classical
noncomputable section

private theorem angleCover : IsCoveringMap ((↑) : ℝ → Real.Angle) :=
  AddCircle.isCoveringMap_coe (2 * π)

private theorem angle_cont {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    Continuous (fun x => ((f x).arg : Real.Angle)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (Complex.continuousAt_arg_coe_angle (hn x)).comp hf.continuousAt

/-- Total change of a continuous argument, measured in radians.
The default of zero for a path with no continuous argument is irrelevant
on continuous paths avoiding zero. -/
def wind (f : unitInterval → ℂ) : ℝ :=
  if h : ∃ q : unitInterval → ℝ, Continuous q ∧
      ∀ t, (q t : Real.Angle) = (f t).arg then
    h.choose 1 - h.choose 0
  else 0

variable {f : unitInterval → ℂ}

theorem wind_of_lift {q : unitInterval → ℝ} (hq : Continuous q)
    (hl : ∀ t, (q t : Real.Angle) = (f t).arg) : wind f = q 1 - q 0 := by
  have h : ∃ p : unitInterval → ℝ, Continuous p ∧
      ∀ t, (p t : Real.Angle) = (f t).arg := ⟨q, hq, hl⟩
  rw [wind, dite_eq_left h]
  let r (t : unitInterval) := q t + (h.choose 0 - q 0)
  have hr : Continuous r := hq.add continuous_const
  have eq : h.choose = r := by
    refine angleCover.eq_of_comp_eq h.choose_spec.1 hr ?_ 0 ?_
    · funext t
      change (h.choose t : Real.Angle) = (r t : Real.Angle)
      unfold r
      rw [Angle.coe_add, Angle.coe_sub, h.choose_spec.2, h.choose_spec.2, hl, hl,
        sub_self, add_zero]
    · unfold r
      ring
  rw [congrFun eq 1]
  unfold r
  ring

theorem wind_lift (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    ∃ q : unitInterval → ℝ, Continuous q ∧ ∀ t, (q t : Real.Angle) = (f t).arg := by
  let g : C(unitInterval, Real.Angle) := ⟨_, angle_cont hf hn⟩
  obtain ⟨Q, hQ, _⟩ := angleCover.exists_path_lifts g (f 0).arg rfl
  exact ⟨Q, Q.continuous, fun t => congrFun hQ t⟩

theorem wind_coe (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    (wind f : Real.Angle) = ((f 1).arg : Real.Angle) - (f 0).arg := by
  obtain ⟨q,hq,hl⟩ := wind_lift hf hn
  rw [wind_of_lift hq hl, Angle.coe_sub, hl, hl]

theorem wind_reverse (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    wind (fun t => f (unitInterval.symm t)) = -wind f := by
  obtain ⟨q,hq,hl⟩ := wind_lift hf hn
  rw [wind_of_lift hq hl, wind_of_lift (hq.comp unitInterval.continuous_symm)
    (fun t => hl (unitInterval.symm t))]
  simp

theorem wind_slitPlane (hf : Continuous f) (hs : ∀ t, f t ∈ Complex.slitPlane) :
    wind f = (f 1).arg - (f 0).arg := by
  have hq : Continuous (fun t => (f t).arg) :=
    continuous_iff_continuousAt.mpr fun t => (Complex.continuousAt_arg (hs t)).comp hf.continuousAt
  exact wind_of_lift hq (fun _ => rfl)

theorem continuous_wind {X : Type*} [TopologicalSpace X] {f : X → unitInterval → ℂ}
    (hf : Continuous (Function.uncurry f)) (hn : ∀ x t, f x t ≠ 0) :
    Continuous (fun x => wind (f x)) := by
  have h₁ : Continuous (fun p : unitInterval × X => ((f p.2 p.1).arg : Real.Angle)) :=
    angle_cont (hf.comp continuous_swap) (fun _ => hn _ _)
  have h₀ : Continuous (fun p : unitInterval × X => ((f p.2 0).arg : Real.Angle)) :=
    angle_cont (hf.comp (continuous_snd.prodMk continuous_const)) (fun _ => hn _ _)
  let H : C(unitInterval × X, Real.Angle) := ⟨_, h₁.sub h₀⟩
  let z := ContinuousMap.const X (0 : ℝ)
  have init (x : X) : H (0, x) = (z x : Real.Angle) := by
    change ((f x 0).arg : Real.Angle) - (f x 0).arg = ((0 : ℝ) : Real.Angle)
    rw [sub_self, Angle.coe_zero]
  let L := angleCover.liftHomotopy H z init
  have hL (t : unitInterval) (x : X) :
      (L (t,x) : Real.Angle) = ((f x t).arg : Real.Angle) - (f x 0).arg :=
    congrFun (angleCover.liftHomotopy_lifts H z init) (t,x)
  have hw (x : X) : wind (f x) = L (1,x) := by
    let q (t : unitInterval) := L (t,x) + (f x 0).arg
    have hq : Continuous q := (L.continuous.comp (Continuous.prodMk_left x)).add continuous_const
    have hl (t) : (q t : Real.Angle) = (f x t).arg := by
      unfold q
      rw [Angle.coe_add, hL, sub_add_cancel]
    have hzero : L (0,x) = 0 := angleCover.liftHomotopy_zero H z init x
    rw [wind_of_lift hq hl]
    unfold q
    rw [hzero, zero_add, add_sub_cancel_right]
  simp_rw [hw]
  exact L.continuous.comp (continuous_const.prodMk continuous_id)

/-- A continuous real angle for all forward chords of a simple arc.
Interpolate each parameter pair from (0,1). The interpolation stays in
the region of strictly ordered pairs, so no chord vanishes. -/
theorem arc_lift {γ : unitInterval → ℂ} (hc : Continuous γ) (hi : Function.Injective γ) :
    ∃ L : {p : unitInterval × unitInterval // p.1 < p.2} → ℝ, Continuous L ∧
      ∀ p, (L p : Real.Angle) = (γ p.val.2 - γ p.val.1).arg := by
  let X := {p : unitInterval × unitInterval // p.1 < p.2}
  let path (p : X) (t : unitInterval) :=
    γ (unitInterval.symm (t * unitInterval.symm p.val.2)) - γ (t * p.val.1)
  have hp : Continuous (Function.uncurry path) := by
    have hf : Continuous (fun z : X × unitInterval => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact (hc.comp (unitInterval.continuous_symm.comp
      (continuous_snd.mul (unitInterval.continuous_symm.comp hf.snd)))).sub
      (hc.comp (continuous_snd.mul hf.fst))
  have hn (p : X) (t : unitInterval) : path p t ≠ 0 := by
    have ht : p.val.2 ≤ unitInterval.symm (t * unitInterval.symm p.val.2) := by
      exact (unitInterval.symm_symm _).symm.trans_le
        (unitInterval.symm_le_symm.mpr unitInterval.mul_le_right)
    have hl := lt_of_le_of_lt (unitInterval.mul_le_right (x := t)) p.property
    exact sub_ne_zero.mpr (hi.ne (hl.trans_le ht).ne')
  refine ⟨fun p => wind (path p) + (γ 1 - γ 0).arg,
    (continuous_wind hp hn).add continuous_const, fun p => ?_⟩
  have hp' : Continuous (path p) := hp.comp (continuous_const.prodMk continuous_id)
  rw [Angle.coe_add, wind_coe hp' (hn p)]
  simp [path]

/-- Affine parametrization of the subinterval [t,1]. -/
def tail (t u : unitInterval) : unitInterval := unitInterval.symm (unitInterval.symm t * unitInterval.symm u)

theorem continuous_tail : Continuous (Function.uncurry tail) :=
  unitInterval.continuous_symm.comp ((unitInterval.continuous_symm.comp continuous_fst).mul
    (unitInterval.continuous_symm.comp continuous_snd))

@[simp] theorem tail_zero (t : unitInterval) : tail t 0 = t := by simp [tail]
@[simp] theorem tail_one (t : unitInterval) : tail t 1 = 1 := by simp [tail]

theorem tail_val (t u : unitInterval) :
    (tail t u : ℝ) = (t : ℝ) + (1 - (t : ℝ)) * u := by
  change 1 - (1 - (t : ℝ)) * (1 - (u : ℝ)) = _
  ring

theorem wind_concat (hf : Continuous f) (hn : ∀ t, f t ≠ 0) (t : unitInterval) :
    wind f = wind (fun u => f (t * u)) + wind (fun u => f (tail t u)) := by
  obtain ⟨q,hq,hl⟩ := wind_lift hf hn
  have c₁ : Continuous (fun u => t * u) := continuous_const.mul continuous_id
  have c₂ : Continuous (tail t) := continuous_tail.comp (continuous_const.prodMk continuous_id)
  rw [wind_of_lift hq hl, wind_of_lift (hq.comp c₁) (fun u => hl (t * u)),
    wind_of_lift (hq.comp c₂) (fun u => hl (tail t u))]
  simp only [Function.comp_apply, mul_one, mul_zero, tail_one, tail_zero]
  ring

end
end PlanarHost
