module
public import StrictLogarithmicJacobian15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

def actualLogJac (f : Vec d → Vec n) (t : Vec d) : Matrix (Fin n) (Fin d) ℂ :=
  fun i j => deriv (fun s => f (toricLine t (Pi.single j 1) s) i) 0 / f t i

theorem actualLogJac_near_corner (C : Rows n d) (f : Vec d → Vec n) (u : Fin n → Vec d → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0)
    (eq : ∀ᶠ t in 𝓝 (0 : Vec d), Torus t → ∀ i, f t i = u i t * monMap C t i) :
    ∀ᶠ t in 𝓝 (0 : Vec d), Torus t → actualLogJac f t = cornerJac C u t := by
  have hg : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ i, u i t ≠ 0 ∧ DifferentiableAt ℂ (u i) t :=
    eventually_all.mpr fun i => ((ha i).continuousAt.tendsto.eventually_ne (nz i)).and
      ((ha i).eventually_analyticAt.mono fun _ h => h.differentiableAt)
  filter_upwards [eq.eventually_nhds,hg] with t hl good ht
  ext i j
  rw [cornerJac_actual C u t ht (fun j => (good j).1) (fun j => (good j).2)]
  unfold actualLogJac
  rw [hl.self_of_nhds ht i]
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  have tl : Tendsto (toricLine t (Pi.single j 1)) (𝓝 0) (𝓝 t) := by
    simpa using (hasDerivAt_toricLine t (Pi.single j 1)).continuousAt.tendsto
  filter_upwards [tl.eventually hl] with s hs
  exact hs (fun k => mul_ne_zero (ht k) (expo_torus _ k)) i

def castOrders (C : Rows n d) : Matrix (Fin n) (Fin d) ℂ := fun i j => (C i j : ℂ)

/-- The chart limit of the true logarithmic volume coefficient, using the
actual torus-map derivatives (not a stipulated residue or a degree). -/
theorem log_volume_residue (P : Matrix (Fin d) (Fin n) ℂ) (C : Rows n d)
    (f : Vec d → Vec n) (u : Fin n → Vec d → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0)
    (eq : ∀ᶠ t in 𝓝 (0 : Vec d), Torus t → ∀ i, f t i = u i t * monMap C t i) :
    Tendsto (fun t => (P * actualLogJac f t).det) (𝓝[{t | Torus t}] (0:Vec d))
      (𝓝 (P * castOrders C).det) := by
  have cont : Continuous fun M : Matrix (Fin n) (Fin d) ℂ => (P * M).det :=
    (continuous_const.matrix_mul continuous_id).matrix_det
  have lim := cont.continuousAt.tendsto.comp (cornerJac_continuousAt C u ha nz).tendsto
  rw [cornerJac_zero] at lim
  apply (lim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actualLogJac_near_corner C f u ha nz eq),
    self_mem_nhdsWithin] with t h ht
  exact congrArg (fun M => (P * M).det) (h ht).symm

theorem quotient_injective_of_order_det (H : Submodule ℂ (Vec n)) (P : Matrix (Fin d) (Fin n) ℂ)
    (ker : H ≤ LinearMap.ker P.mulVecLin) (C : Rows n d) (nz : (P * castOrders C).det ≠ 0) :
    Function.Injective (H.mkQ.comp (integralRows C)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : P *ᵥ integralRows C x = 0 := ker ((Submodule.Quotient.mk_eq_zero H).mp hx)
  have ce : castOrders C *ᵥ x = integralRows C x := by
    ext i; simp [Matrix.mulVec,dotProduct,integralRows_apply,addMap,lin,castOrders]
  apply (P * castOrders C).mulVec_injective_of_det_ne_zero nz
  rwa [Matrix.mulVec_zero,← Matrix.mulVec_mulVec,ce]

end EAC.ResultI.StrictCone
end
