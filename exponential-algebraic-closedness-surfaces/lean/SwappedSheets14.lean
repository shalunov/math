module
public import TameInverse14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns

theorem swap_smooth {N : ℕ} {f : Space 2 → ℝ} {u : Space 2} (h : ContDiffAt ℝ N f u) :
    ContDiffAt ℝ N (chartSwap f) u := by
  apply contDiffAt_pi.mpr;intro j;fin_cases j
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.contDiffAt
  exact h

theorem swap_part {g h : Space 2 → ℝ} {u : Space 2} (hg : DifferentiableAt ℝ g (chartSwap h u))
    (hh : DifferentiableAt ℝ h u) :
    SurfaceSigns.part (g ∘ chartSwap h) u 1 = SurfaceSigns.part h u 1 * SurfaceSigns.part g (chartSwap h u) 1 := by
  let d := fderiv ℝ h u
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let D : Space 2 →L[ℝ] Space 2 := ContinuousLinearMap.pi (![p,d] : Fin 2 → (Space 2 →L[ℝ] ℝ))
  have hD : HasFDerivAt (chartSwap h) D u := by
    apply hasFDerivAt_pi.mpr;intro i;fin_cases i
    · exact p.hasFDerivAt
    exact hh.hasFDerivAt
  have e : D (SurfaceSigns.axis 1) = SurfaceSigns.part h u 1 • SurfaceSigns.axis 1 := by
    funext k;fin_cases k <;> simp [D,p,d,SurfaceSigns.axis,SurfaceSigns.part]
  unfold SurfaceSigns.part
  rw [(hg.hasFDerivAt.comp u hD).fderiv,ContinuousLinearMap.comp_apply,e,map_smul,smul_eq_mul]
  rfl

/-- A possibly discontinuous global root rank is enough: only its relative
continuity at this one base point and exact membership in the selected fibres
are needed to transfer the local inverse. -/
theorem selector_inverse_germ {N : ℕ} (hN : 0 < N) {f s : Space 2 → ℝ} {D : Set (Space 2)}
    {v : Space 2} (hv : v ∈ D) (hs : ContinuousWithinAt s D v)
    (eqs : ∀ w ∈ D, f (chartSwap s w) = w 1)
    (hf : ContDiffAt ℝ N f (chartSwap s v)) (large : 1 ≤ |SurfaceSigns.part f (chartSwap s v) 1|) :
    ∃ h : Space 2 → ℝ, ContDiffAt ℝ N h v ∧ h v = s v ∧ s =ᶠ[𝓝[D] v] h ∧
      SurfaceSigns.part h v 1 * SurfaceSigns.part f (chartSwap s v) 1 = 1 ∧ |SurfaceSigns.part h v 1| ≤ 1 := by
  have e (w) (hw : w ∈ D) : chartSwap f (chartSwap s w) = w := by
    funext j;fin_cases j
    · rfl
    exact eqs w hw
  have hnz : SurfaceSigns.part f (chartSwap s v) 1 ≠ 0 := by
    intro h;rw [h,abs_zero] at large;linarith
  obtain ⟨h,hh,he,_,hl,d⟩ := swap_inverse hN hf hnz
  rw [e v hv] at hh he d
  have hs' : ContinuousWithinAt (chartSwap s) D v := by
    apply continuousWithinAt_pi.mpr;intro j;fin_cases j
    · exact (continuous_apply 0).continuousWithinAt
    exact hs
  have hbound := congrArg abs d
  rw [abs_mul,abs_one] at hbound
  refine ⟨h,hh,he,?_,d,?_⟩
  · filter_upwards [hs'.tendsto.eventually hl,self_mem_nhdsWithin] with w hw hwD
    rw [e w hwD] at hw;exact hw.symm
  calc _ = |SurfaceSigns.part h v 1| * 1 := (mul_one _).symm
       _ ≤ _ := (mul_le_mul_of_nonneg_left large (abs_nonneg _)).trans_eq hbound

/-- Dominant pivot, simultaneous in all target coordinates. Every other
component is divided by the same nonzero vertical derivative, on the same
finite-smooth chart: no independent inverses or independent parameter grids. -/
theorem selector_vector_germs {J : Type} {N : ℕ} (hN : 0 < N) {f s : Space 2 → ℝ} {D : Set (Space 2)}
    {v : Space 2} (hv : v ∈ D) (hs : ContinuousWithinAt s D v)
    (eqs : ∀ w ∈ D, f (chartSwap s w) = w 1)
    (hf : ContDiffAt ℝ N f (chartSwap s v)) (large : 1 ≤ |SurfaceSigns.part f (chartSwap s v) 1|)
    {G : J → Space 2 → ℝ} (hG : ∀ j, ContDiffAt ℝ N (G j) (chartSwap s v))
    (dominant : ∀ j, |SurfaceSigns.part (G j) (chartSwap s v) 1| ≤ |SurfaceSigns.part f (chartSwap s v) 1|) :
    ∃ H : J → Space 2 → ℝ, ∀ j, ContDiffAt ℝ N (H j) v ∧
      (G j ∘ chartSwap s) =ᶠ[𝓝[D] v] H j ∧ |SurfaceSigns.part (H j) v 1| ≤ 1 := by
  obtain ⟨h,hh,e,eqg,d,_⟩ := selector_inverse_germ hN hv hs eqs hf large
  have E : chartSwap h v = chartSwap s v := by simp [chartSwap,e]
  refine ⟨fun j => G j ∘ chartSwap h,?_⟩
  intro j
  have g : ContDiffAt ℝ N (G j) (chartSwap h v) := E.symm ▸ hG j
  have hn' : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨g.comp v (swap_smooth hh),?_,?_⟩
  · filter_upwards [eqg] with w hw
    simp [Function.comp_apply,chartSwap,hw]
  have dq := congrArg abs d
  rw [abs_mul,abs_one] at dq
  rw [swap_part (g.differentiableAt hn') (hh.differentiableAt hn'),E,abs_mul]
  exact (mul_le_mul_of_nonneg_left (dominant j) (abs_nonneg _)).trans_eq dq
end EAC.ResultI.Count.HP.Uniform.Trace14
end
