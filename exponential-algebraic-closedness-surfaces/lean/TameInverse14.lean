module
public import TameStrong14
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns

theorem inverse_finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {f : E → E} {x : E} {N : ℕ} (hN : 0 < N)
    (h : ContDiffAt ℝ N f x) (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ g : E → E, ContDiffAt ℝ N g (f x) ∧ (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  let L := fderiv ℝ f x
  have inj : Function.Injective L.toLinearMap := hi
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have hn : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hd : HasFDerivAt f e.toContinuousLinearMap x := h.differentiableAt hn |>.hasFDerivAt
  have H := h.hasStrictFDerivAt' hd hn
  exact ⟨h.localInverse hd hn,h.to_localInverse hd hn,H.eventually_left_inverse,H.eventually_right_inverse⟩

def chartSwap (f : Space 2 → ℝ) (v : Space 2) : Space 2 := ![v 0,f v]

theorem swap_inverse {N : ℕ} (hn : 0 < N) {f : Space 2 → ℝ} {z : Space 2}
    (hf : ContDiffAt ℝ N f z) (hnz : SurfaceSigns.part f z 1 ≠ 0) :
    ∃ h : Space 2 → ℝ, ContDiffAt ℝ N h (chartSwap f z) ∧ h (chartSwap f z) = z 1 ∧
      (∀ᶠ u in 𝓝 (chartSwap f z), f ![u 0,h u] = u 1) ∧
      (∀ᶠ u in 𝓝 z, h (chartSwap f u) = u 1) ∧
      SurfaceSigns.part h (chartSwap f z) 1 * SurfaceSigns.part f z 1 = 1 := by
  let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
  let L := fderiv ℝ f z
  let T := chartSwap f
  let dT : Space 2 →L[ℝ] Space 2 := ContinuousLinearMap.pi (![p 0,L] : Fin 2 → (Space 2 →L[ℝ] ℝ))
  have hn' : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn.ne'
  have st : ContDiffAt ℝ N T z := by
    apply contDiffAt_pi.mpr;intro i;fin_cases i
    · exact (p 0).contDiff.contDiffAt
    exact hf
  have dt : HasFDerivAt T dT z := by
    apply hasFDerivAt_pi.mpr;intro i;fin_cases i
    · exact (p 0).hasFDerivAt
    exact hf.differentiableAt hn' |>.hasFDerivAt
  have inj : Function.Injective (fderiv ℝ T z) := by
    rw [dt.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have v0 : v 0 = 0 := congrFun hv 0
    have v1 : L v = 0 := congrFun hv 1
    have eq : v = v 1 • SurfaceSigns.axis 1 := by
      funext k;fin_cases k <;> simp [SurfaceSigns.axis,Pi.single_apply,v0]
    rw [eq,map_smul,smul_eq_mul] at v1
    have vv := (mul_eq_zero.mp v1).resolve_right hnz
    rw [eq,vv,zero_smul]
  obtain ⟨g,hg,left,right⟩ := inverse_finite hn st inj
  let h := fun u => g u 1
  have dh : ContDiffAt ℝ N h (T z) := (p 1).contDiff.contDiffAt.comp (T z) hg
  have l : ∀ᶠ u in 𝓝 z, h (T u) = u 1 := left.mono fun _ e => congrFun e 1
  refine ⟨h,dh,l.self_of_nhds,?_,l,?_⟩
  · filter_upwards [right] with v hv
    have g0 : g v 0 = v 0 := congrFun hv 0
    have g1 : f (g v) = v 1 := congrFun hv 1
    have e : (![v 0,h v] : Space 2) = g v := by funext i;fin_cases i;exact g0.symm;rfl
    rw [e,g1]
  have cmp := (dh.differentiableAt hn').hasFDerivAt.comp z dt
  have pe := cmp.unique ((p 1).hasFDerivAt.congr_of_eventuallyEq l)
  have v := congrArg (fun A : Space 2 →L[ℝ] ℝ => A (SurfaceSigns.axis 1)) pe
  have e : dT (SurfaceSigns.axis 1) = SurfaceSigns.part f z 1 • SurfaceSigns.axis 1 := by
    funext j;fin_cases j <;> simp [dT,p,L,SurfaceSigns.part,SurfaceSigns.axis,Pi.single_apply]
  change fderiv ℝ h (T z) (dT (SurfaceSigns.axis 1)) = 1 at v
  rw [e,map_smul,smul_eq_mul] at v
  simpa only [SurfaceSigns.part,mul_comm] using v

theorem swap_inverse_bounded {N : ℕ} (hn : 0 < N) {f : Space 2 → ℝ} {z : Space 2}
    (hf : ContDiffAt ℝ N f z) (large : 1 ≤ |SurfaceSigns.part f z 1|) :
    ∃ h : Space 2 → ℝ, ContDiffAt ℝ N h (chartSwap f z) ∧ h (chartSwap f z) = z 1 ∧
      (∀ᶠ u in 𝓝 (chartSwap f z), f ![u 0,h u] = u 1) ∧
      (∀ᶠ u in 𝓝 z, h (chartSwap f u) = u 1) ∧ |SurfaceSigns.part h (chartSwap f z) 1| ≤ 1 := by
  have hnz : SurfaceSigns.part f z 1 ≠ 0 := fun h => by rw [h,abs_zero] at large;linarith
  obtain ⟨h,hh,e,r,l,d⟩ := swap_inverse hn hf hnz
  refine ⟨h,hh,e,r,l,?_⟩
  have eq := congrArg abs d
  rw [abs_mul,abs_one] at eq
  calc _ = |SurfaceSigns.part h (chartSwap f z) 1| * 1 := (mul_one _).symm
       _ ≤ _ := (mul_le_mul_of_nonneg_left large (abs_nonneg _)).trans_eq eq
end EAC.ResultI.Count.HP.Uniform.Trace14
end
