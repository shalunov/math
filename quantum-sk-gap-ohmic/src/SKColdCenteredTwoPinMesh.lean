module
public import SKColdPhysicalCyclicReflection
import all SKColdPhysicalCyclicReflection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

/-- The exact distinct cyclic quadrature weight used for the original
periodized bath, with the same centered sampling grid at every depth. -/
def centeredDistinctWeight {β : ℝ} (hβ : 0<β) (K : ℝ→ℝ) (m : ℕ) (y : PathP) : ℝ :=
  let g := physicalPeriodGrid β hβ
  Real.exp (distinctCyclicAction (g.step m) (periodizedBath β K)
    (centeredCycleGrid (m+1) (g.step m)) y)

theorem centeredDistinctWeight_meas {β : ℝ} (hβ : 0<β) (K : ℝ→ℝ) (m : ℕ) :
    Measurable (centeredDistinctWeight hβ K m) := by
  exact distinct_weight_meas _ _ _

theorem centeredDistinctWeight_uniform {β : ℝ} (hβ : 0<β) {K : ℝ→ℝ}
    {B : ℝ} (hBK : ∀ s,|periodizedBath β K s|≤B) (m : ℕ) (y : PathP) :
    Real.exp (-(β^2*B/2))≤centeredDistinctWeight hβ K m y ∧
      |centeredDistinctWeight hβ K m y|≤Real.exp (β^2*B/2) := by
  let g := physicalPeriodGrid β hβ
  have h := abs_le.mp (distinctAction_abs_uniform (physicalPeriodGrid_scale β hβ m)
    hBK (centeredCycleGrid (m+1) (g.step m)) y)
  exact ⟨Real.exp_le_exp.mpr h.1,by
    unfold centeredDistinctWeight
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr h.2⟩

/-- Same physical distinct-weight quadrature, now for an arbitrary
bounded convergent sampled test, under any normalized path law. In
particular this does not require the centered finite clock path law
to be globally a RateP law. -/
theorem centered_distinct_mesh_bounded_test_limit
    {ν : Measure PathP} [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ s,0≤K s) (hm : AntitoneOn K (Ici (0:ℝ)))
    {F : ℕ→PathP→ℝ} {f : PathP→ℝ} (hF : ∀ m,Measurable (F m))
    (hBound : ∀ m y,|F m y|≤1)
    (hLimit : ∀ y,Tendsto (fun m=>F m y) atTop (𝓝 (f y))) :
    Tendsto (fun m=>ratioP ν (centeredDistinctWeight hβ K m) (F m)) atTop
      (𝓝 (freeResponse ν (β/2) (periodizedBath β K) f)) := by
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  let x (m : ℕ) := centeredCycleGrid (q m) (g.step m)
  let P := periodizedBath β K
  obtain ⟨B,hB,hBK⟩ := periodizedBath_uniform_bounded hβ hI he hp hm
  have hPC : Continuous P := periodizedBath_continuous hβ hC hI he hp hm
  have hsc (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  have hqR (m : ℕ) : g.step m*(q m:ℝ)=β/2 := by
    rw [hsc m]
    simp only [r,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hGrid : ∀ᶠ m in atTop,∀ y,
      freeMeshAction g m (β/2) P y=inclusiveCyclicAction (g.step m) P (x m) y := by
    filter_upwards [g.left.eventually (eventually_ge_atTop (β/2)),
      g.right.eventually (eventually_ge_atTop (β/2))] with m hL hR y
    rw [←hqR m] at hL hR ⊢
    have h₁ : q m≤(g.root m).val := by
      exact_mod_cast (mul_le_mul_iff_right₀ (g.pos m)).mp hL
    have h₂ : (g.root m).val+q m≤g.edges m := by
      have hh := (mul_le_mul_iff_right₀ (g.pos m)).mp hR
      have h' : ((g.root m).val:ℝ)+q m≤g.edges m := by linarith
      exact_mod_cast h'
    exact inclusive_cyclic_action_eq g m (q m) h₁ h₂ _ y
  let err (m : ℕ) := (β*g.step m+(g.step m)^2/2)*B
  have herr : Tendsto err atTop (𝓝 0) := by
    have h := ((g.fine.const_mul β).add ((g.fine.pow 2).div_const 2)).mul_const B
    simpa only [err,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_div,add_zero,zero_mul] using h
  have hErr : ∀ᶠ m in atTop,∀ y,
      |freeMeshAction g m (β/2) P y-distinctCyclicAction (g.step m) P (x m) y|≤err m := by
    filter_upwards [hGrid] with m hm y
    rw [hm y]
    exact cyclic_duplicate_error _ _ (hsc m) hBK (x m) y
  have hA (y : PathP) : Tendsto (fun m=>distinctCyclicAction (g.step m) P (x m) y) atTop
      (𝓝 (freeAction (β/2) P y)) := by
    have h1 := boundedMeshAction_limit g (β/2) hPC hB hBK y
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using h1.sub herr)
      (by simpa only [add_zero] using h1.add herr)
    · filter_upwards [hErr] with m h
      have hh := (abs_le.mp (h y)).2
      linarith only [hh]
    · filter_upwards [hErr] with m h
      have hh := (abs_le.mp (h y)).1
      linarith only [hh]
  have hW (y : PathP) : Tendsto (fun m=>centeredDistinctWeight hβ K m y)
      atTop (𝓝 (freeWeight (β/2) P y)) := (Real.continuous_exp.tendsto _).comp (hA y)
  have hWB (m : ℕ) (y : PathP) : |centeredDistinctWeight hβ K m y|≤Real.exp (β^2*B/2) :=
    (centeredDistinctWeight_uniform hβ hBK m y).2
  unfold freeResponse ratioP
  refine Tendsto.div ?_ ?_ (freeWeight_pos hPC.measurable hBK (β/2)).ne'
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (β^2*B/2))
      (Eventually.of_forall fun m=>((centeredDistinctWeight_meas hβ K m).mul (hF m)).aestronglyMeasurable)
      (Eventually.of_forall fun m=>Eventually.of_forall fun y=>?_ )
      (integrable_const _) (Eventually.of_forall fun y=>(hW y).mul (hLimit y))
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (hWB m y) (hBound m y) (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (β^2*B/2))
      (Eventually.of_forall fun m=>(centeredDistinctWeight_meas hβ K m).aestronglyMeasurable)
      (Eventually.of_forall fun m=>Eventually.of_forall fun y=>?_ )
      (integrable_const _) (Eventually.of_forall hW)
    simpa only [Real.norm_eq_abs] using hWB m y

/-- Exact arbitrary-pair finite normalization of the same physical
centered quadrature rule. Only the two retained vertex marks move;
the state-independent diagonal cancellation is unchanged. -/
theorem actual_centered_cyclic_sample_two
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β h : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hh : 0<h)
    {K : ℝ→ℝ} (hi : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ)))
    (r q : ℕ) [NeZero r] (hq : r=2*q) (hb : β=h*r)
    (z₁ z₂ : ℤ) (h₁L : -(q:ℤ)≤z₁) (h₁R : z₁<q) (h₂L : -(q:ℤ)≤z₂) (h₂R : z₂<q) :
    spinExpect (summablePeriodAction physicalDisp (physicalDispJ Γ h K))
      (endpointParity (project r z₁) (project r z₂)) =
      ratioP (physicalLoopPrior μ β)
        (fun y=>Real.exp (distinctCyclicAction h (periodizedBath β K)
          (fun i : Fin (r+1)=>h*((i.val:ℝ)-q)) y))
        (fun y=>signP y (h*(z₁:ℝ))*signP y (h*(z₂:ℝ))) := by
  cases r with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    let x (i : Fin (n+2)) := h*((i.val:ℝ)-q)
    let idx (z : ℤ) (_ : -(q:ℤ)≤z) (_ : z<q) : Fin (n+1) := ⟨((q:ℤ)+z).toNat,by omega⟩
    let a := idx z₁ h₁L h₁R
    let b := idx z₂ h₂L h₂R
    have hc (z : ℤ) (hL : -(q:ℤ)≤z) (hR : z<q) :
        (↑(idx z hL hR).val:ℤ)=(q:ℤ)+z := Int.toNat_of_nonneg (by omega)
    have hTag (z : ℤ) (hL : -(q:ℤ)≤z) (hR : z<q) :
        x (idx z hL hR).castSucc=h*(z:ℝ) := by
      have hv : ((idx z hL hR).val:ℝ)=(q:ℝ)+(z:ℝ) := by exact_mod_cast hc z hL hR
      change h*(((idx z hL hR).val:ℝ)-q)=_
      rw [hv]
      ring
    have hqR : ((n+1:ℕ):ℝ)=2*q := by exact_mod_cast hq
    have hxc : regular h x := by intro i j; dsimp [x]; ring
    have hxl : x 0= -β/2 := by
      simp only [x,Fin.val_zero,Nat.cast_zero]
      rw [hb,hqR]
      ring
    have hxr : x (Fin.last (n+1))=β/2 := by
      change h*(((n+1:ℕ):ℝ)-q)=_
      rw [hb,hqR]
      ring
    let e := finResidue n
    have hE (z : ℤ) (hL : -(q:ℤ)≤z) (hR : z<q) :
        e (idx z hL hR)=project (n+1) z+(q:ZMod (n+1)) := by
      have hz : (((idx z hL hR).val:ℕ):ZMod (n+1))=(q:ZMod (n+1))+(z:ZMod (n+1)) := by
        simpa only [Int.cast_natCast,Int.cast_add] using
          congrArg (fun j : ℤ=>(j:ZMod (n+1))) (hc z hL hR)
      rw [finResidue_apply,hz]
      exact add_comm _ _
    calc
      _ = spinExpect (summablePeriodAction physicalDisp (physicalDispJ Γ h K))
          (endpointParity (e a) (e b)) := by
        rw [show e a=_ from hE z₁ h₁L h₁R,show e b=_ from hE z₂ h₂L h₂R]
        exact summable_period_pair_translate physicalDisp (physicalDispJ Γ h K)
          (project (n+1) z₁) (project (n+1) z₂) (q:ZMod (n+1))
      _ = _ := by
        have hbn : β=h*((n:ℝ)+1) := by simpa only [Nat.cast_add,Nat.cast_one] using hb
        rw [original_cyclic_winding_samples n prior hΓ hβ hh hbn hi he hp hm hxc hxl hxr]
        simp only [e,Equiv.symm_apply_apply]
        simp_rw [←distinctCyclicAction_exact n hxc K]
        congr 1
        funext y
        change signP y (x a.castSucc)*signP y (x b.castSucc)=_
        rw [show x a.castSucc=_ from hTag z₁ h₁L h₁R,show x b.castSucc=_ from hTag z₂ h₂L h₂R]

end SKCold
end
#print axioms SKCold.centered_distinct_mesh_bounded_test_limit
#print axioms SKCold.actual_centered_cyclic_sample_two
