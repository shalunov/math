module
public import SKColdCenteredCyclicGrid
public import SKColdCyclicTranslation
public import SKColdWindingPinsAligned

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

/-- The original centered conditioned-circle local covariance at the
fixed physical period, with the full actual periodized bath. -/
def physicalCyclicResponse (μ : Measure PathP) (β : ℝ) (K : ℝ→ℝ) (t : ℝ) : ℝ :=
  freeResponse (physicalLoopPrior μ β) (β/2) (periodizedBath β K)
    (fun y=>signP y 0*signP y t)

/-- Exact finite centered cyclic normalization at the actual zero and
the actual integer mark, provided the mark has not crossed the cut. -/
theorem actual_centered_cyclic_sample {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β h : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hh : 0<h)
    {K : ℝ→ℝ} (hi : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ)))
    (r q : ℕ) [NeZero r] (hq : r=2*q) (hb : β=h*r)
    (z : ℤ) (hzL : -(q:ℤ)≤z) (hzR : z<q) :
    spinExpect (summablePeriodAction physicalDisp (physicalDispJ Γ h K))
      (endpointParity (0:ZMod r) (project r z)) =
      ratioP (physicalLoopPrior μ β)
        (fun y=>Real.exp (distinctCyclicAction h (periodizedBath β K)
          (fun i : Fin (r+1)=>h*((i.val:ℝ)-q)) y))
        (fun y=>signP y 0*signP y (h*(z:ℝ))) := by
  cases r with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    let x (i : Fin (n+2)) := h*((i.val:ℝ)-q)
    let a : Fin (n+1) := ⟨q,by omega⟩
    let b : Fin (n+1) := ⟨((q:ℤ)+z).toNat,by omega⟩
    have ha : x a.castSucc=0 := by simp [x,a]
    have hb' : x b.castSucc=h*(z:ℝ) := by
      have hqz : 0≤(q:ℤ)+z := by omega
      have hbv : ((b.val:ℕ):ℤ)=(q:ℤ)+z := Int.toNat_of_nonneg hqz
      have hbr : (b.val:ℝ)=(q:ℝ)+z := by exact_mod_cast hbv
      change h*((b.val:ℝ)-q)=_
      rw [hbr]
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
    have eA : e a=(q:ZMod (n+1)) := finResidue_apply n a
    have eB : e b=project (n+1) z+(q:ZMod (n+1)) := by
      have hqz : 0≤(q:ℤ)+z := by omega
      have h : ((b.val:ℕ):ℤ)=(q:ℤ)+z := Int.toNat_of_nonneg hqz
      have hz : ((b.val:ℕ):ZMod (n+1))=(q:ZMod (n+1))+(z:ZMod (n+1)) := by
        have hp' := congrArg (fun i : ℤ=>(i:ZMod (n+1))) h
        simpa only [Int.cast_natCast,Int.cast_add] using hp'
      rw [finResidue_apply,hz]
      exact add_comm _ _
    calc
      _ = spinExpect (summablePeriodAction physicalDisp (physicalDispJ Γ h K))
          (endpointParity (e a) (e b)) := by
        rw [eA,eB]
        simpa only [zero_add] using summable_period_pair_translate physicalDisp (physicalDispJ Γ h K)
          (0:ZMod (n+1)) (project (n+1) z) (q:ZMod (n+1))
      _ = _ := by
        have hbn : β=h*((n:ℝ)+1) := by simpa only [Nat.cast_add,Nat.cast_one] using hb
        rw [original_cyclic_winding_samples n prior hΓ hβ hh hbn hi he hp hm hxc hxl hxr]
        simp only [e,Equiv.symm_apply_apply]
        simp_rw [←distinctCyclicAction_exact n hxc K]
        congr 1
        funext y
        change signP y (x a.castSucc)*signP y (x b.castSucc)=_
        rw [ha,hb']

/-- The actual normalized uncut cyclic current converges to the original
conditioned-loop covariance at fixed beta, for the literal centered even
lattice and a time in the interior of the period. -/
theorem actual_cyclic_winding_continuum
    {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ s,0≤K s) (hm : AntitoneOn K (Ici (0:ℝ)))
    (g : Grid) (q : ℕ→ℕ) (hq : ∀ m,0<q m) (hsc : ∀ m,β=g.step m*((2*q m:ℕ):ℝ))
    (ht : t∈Ioo (-β/2) (β/2)) :
    Tendsto (windingCircleMesh g (fun m=>2*q m) (fun m=>by have h:=hq m; omega) Γ K
      (fun m=>rightSampleDisp g m t)) atTop (𝓝 (ENNReal.ofReal (physicalCyclicResponse μ β K t))) := by
  let r (m : ℕ) := 2*q m
  let x (m : ℕ) := centeredCycleGrid (q m) (g.step m)
  let z (m : ℕ) := rightSampleDisp g m t
  let u (m : ℕ) := g.step m*(z m:ℝ)
  have hu : Tendsto u atTop (𝓝 t) :=
    (timeLimit g t).congr (fun m=>(rightSampleDisp_time g m t).symm)
  have hr : ∀ᶠ m in atTop,t≤u m := by
    filter_upwards [cellEvent g t] with m h
    change t≤g.step m*(rightSampleDisp g m t:ℝ)
    rw [rightSampleDisp_time]
    exact h.2.le
  let : IsProbabilityMeasure (physicalLoopPrior μ β) := physicalLoopPrior_probability prior hΓ hβ
  obtain ⟨B,hB,hBK⟩ := periodizedBath_uniform_bounded hβ hI he hp hm
  have hqR (m : ℕ) : g.step m*(q m:ℝ)=β/2 := by
    rw [hsc m]
    push_cast
    ring
  have hg : ∀ᶠ m in atTop,∀ y,
      freeMeshAction g m (β/2) (periodizedBath β K) y=
        inclusiveCyclicAction (g.step m) (periodizedBath β K) (x m) y := by
    filter_upwards [g.left.eventually (eventually_ge_atTop (β/2)),
      g.right.eventually (eventually_ge_atTop (β/2))] with m hL hR y
    rw [← hqR m] at hL hR ⊢
    have h₁ : q m≤(g.root m).val := by
      have hh := (mul_le_mul_iff_right₀ (g.pos m)).mp hL
      exact_mod_cast hh
    have h₂ : (g.root m).val+q m≤g.edges m := by
      have hh := (mul_le_mul_iff_right₀ (g.pos m)).mp hR
      have h' : ((g.root m).val:ℝ)+q m≤g.edges m := by linarith
      exact_mod_cast h'
    exact inclusive_cyclic_action_eq g m (q m) h₁ h₂ _ y
  have hLim := distinct_cyclic_mesh_ratio_limit
    (ν:=physicalLoopPrior μ β) g r hsc x hu hr
    (periodizedBath_continuous hβ hC hI he hp hm) hB hBK hg
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLim).congr'
  have hInside : ∀ᶠ m in atTop, u m∈Ioo (-β/2) (β/2) :=
    hu.eventually (Ioo_mem_nhds ht.1 ht.2)
  filter_upwards [hInside] with m hIn
  have hInL : -(q m:ℤ)≤z m := by
    have h' : g.step m*(-(q m:ℝ))≤g.step m*(z m:ℝ) := by
      rw [mul_neg,hqR]
      have h := hIn.1
      change -β/2<g.step m*(z m:ℝ) at h
      linarith only [h]
    exact_mod_cast (mul_le_mul_iff_right₀ (g.pos m)).mp h'
  have hInR : z m<(q m:ℤ) := by
    have h' : g.step m*(z m:ℝ)<g.step m*(q m:ℝ) := by
      rw [hqR]
      exact hIn.2
    exact_mod_cast (mul_lt_mul_iff_right₀ (g.pos m)).mp h'
  let : NeZero (r m) := ⟨by dsimp [r]; have h:=hq m; omega⟩
  unfold windingCircleMesh
  change ENNReal.ofReal (ratioP (physicalLoopPrior μ β)
    (fun y=>Real.exp (distinctCyclicAction (g.step m) (periodizedBath β K) (x m) y))
    (fun y=>signP y 0*signP y (u m)))=ENNReal.ofReal _
  rw [actual_centered_cyclic_sample prior hΓ hβ (g.pos m) hI he hp hm
    (r m) (q m) rfl (hsc m) (z m) hInL hInR]
  rfl

end SKCold
end

#print axioms SKCold.actual_centered_cyclic_sample
#print axioms SKCold.actual_cyclic_winding_continuum
