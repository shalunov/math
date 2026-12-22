module
public import StrictAtlasGluing15
public import StrictCrossingCurrent15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {I : Type} [Fintype I] {d n : ℕ}

theorem integral_real_pos_of_local {F : E d → ℂ} {x : E d} (h : Integrable F)
    (nn : ∀ᵐ t ∂volume, 0 ≤ (F t).re) (positive : ∀ᶠ t in 𝓝 x, 0 < (F t).re) :
    0 < (∫ t, F t).re := by
  change 0 < RCLike.re (∫ t,F t)
  rw [← integral_re h]
  apply (integral_pos_iff_support_of_nonneg_ae nn h.re).2
  obtain ⟨U,sub,op,mem⟩ := _root_.mem_nhds_iff.mp positive
  apply (op.measure_pos volume ⟨x,mem⟩).trans_le
  exact measure_mono (fun t ht => (sub ht).ne')

/-- The compact-atlas mass cancellation cannot coexist with an actual
positive-weight regular chart point where the log volume is nonzero.
No global continuity through polar divisors is assumed. -/
theorem FluxAtlas.impossible_nonvanishing {P:Matrix (Fin (d+1)) (Fin n) ℂ}
    {g:I→Fin n→E d→ℂ} (T:FluxAtlas P g)
    (nn:∀i,∀ᵐ x ∂volume,0≤(T.w i i x).re)
    (localMass:∀i,Integrable (fun x=>T.w i i x*(‖invariantForm P (g i) x axis‖^2:ℝ)) ∧
      Integrable (testedFlux (T.w i i) P (g i)) ∧
      (∫x,T.w i i x*(‖invariantForm P (g i) x axis‖^2:ℝ)) = -∫x,testedFlux (T.w i i) P (g i) x)
    (i:I) (x:E d) (cw:ContinuousAt (T.w i i) x) (pw:0<(T.w i i x).re)
    (cf:ContinuousAt (fun y=>invariantForm P (g i) y axis) x)
    (nf:invariantForm P (g i) x axis ≠ 0) : False := by
  classical
  let F (j:I) (t:E d) := T.w j j t*(‖invariantForm P (g j) t axis‖^2:ℝ)
  have nnF (j) : ∀ᵐ t ∂volume,0≤(F j t).re := by
    filter_upwards [nn j] with t ht
    simpa [F, ←Complex.ofReal_pow,Complex.mul_re] using mul_nonneg ht (sq_nonneg ‖invariantForm P (g j) t axis‖)
  have hj (j) : 0≤ (∫t,F j t).re := by
    change 0 ≤ RCLike.re (∫ t,F j t)
    rw [←integral_re (localMass j).1]; exact integral_nonneg_of_ae (nnF j)
  have hi : 0<(∫t,F i t).re := by
    apply integral_real_pos_of_local (x:=x) (localMass i).1 (nnF i)
    filter_upwards [(Complex.continuous_re.continuousAt.comp cw).eventually (Ioi_mem_nhds pw),
      cf.eventually_ne nf] with t ht hf
    simpa [F, ←Complex.ofReal_pow,Complex.mul_re] using mul_pos ht (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf))
  have pos : 0 < ∑j,(∫t,F j t).re := lt_of_lt_of_le hi
    (Finset.single_le_sum (f:=fun j => (∫t,F j t).re) (fun j _=>hj j) (Finset.mem_univ i))
  have z := congrArg Complex.re (T.mass_zero (fun j=>(localMass j).2.1) (fun j=>(localMass j).2.2))
  simpa [F] using pos.ne' (by simpa [F] using z)

end EAC.ResultI.StrictCone.Atlas15
end
