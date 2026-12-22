module
public import StrictImaginary14
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {p : ℕ} {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

theorem analytic_inverse_germ {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [CompleteSpace E] {f : E → E} {x : E}
    (h : AnalyticAt 𝕜 f x) (hi : Function.Injective (fderiv 𝕜 f x)) :
    ∃ g : E → E, AnalyticAt 𝕜 g (f x) ∧
      (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  let L := fderiv 𝕜 f x
  have hinj : Function.Injective L.toLinearMap := hi
  let e : E ≃L[𝕜] E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
  have hd : HasStrictFDerivAt f e.toContinuousLinearMap x := h.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have hx : x ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨R.symm,?_,hd.eventually_left_inverse,hd.eventually_right_inverse⟩
  obtain ⟨q,hq⟩ := h
  have he : (continuousMultilinearCurryFin1 𝕜 E E) (q 1) = e.toContinuousLinearMap :=
    hq.hasFDerivAt.unique hd.hasFDerivAt
  exact (R.hasFPowerSeriesAt_symm hx hq (i := e)
    ((continuousMultilinearCurryFin1 𝕜 E E).eq_symm_apply.mpr he)).analyticAt

theorem analytic_simple_branch {F : (Fin p → 𝕜) × 𝕜 → 𝕜} {z : (Fin p → 𝕜)} {t d : 𝕜}
    (ha : AnalyticAt 𝕜 F (z,t)) (h0 : F (z,t) = 0)
    (hd : HasDerivAt (fun y => F (z,y)) d t) (hne : d ≠ 0) :
    ∃ g : (Fin p → 𝕜) → 𝕜, AnalyticAt 𝕜 g z ∧ g z = t ∧
      (∀ᶠ u in 𝓝 z, F (u,g u) = 0) ∧
      ∀ᶠ w in 𝓝 (z,t), F w = 0 → g w.1 = w.2 := by
  let T : (Fin p → 𝕜) × 𝕜 → (Fin p → 𝕜) × 𝕜 := fun w => (w.1,F w)
  have ht : AnalyticAt 𝕜 T (z,t) := analyticAt_fst.prod ha
  let L := fderiv 𝕜 F (z,t)
  have hl : HasFDerivAt F L (z,t) := ha.differentiableAt.hasFDerivAt
  have hv : L (0,1) = d := by
    have he := ((hasFDerivAt_const (𝕜 := 𝕜) z t).prodMk (hasFDerivAt_id t)).hasDerivAt
    exact (hl.comp_hasDerivAt t he).unique hd
  have inj : Function.Injective (fderiv 𝕜 T (z,t)) := by
    have h := (ContinuousLinearMap.fst 𝕜 ((Fin p → 𝕜)) 𝕜).hasFDerivAt (x := (z,t)) |>.prodMk hl
    rw [show fderiv 𝕜 T (z,t) = _ from h.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ he
    change (a,L (a,b)) = (0,0) at he
    obtain ⟨rfl,he'⟩ := Prod.mk.inj he
    rw [show ((0:(Fin p → 𝕜)),b) = b • ((0:(Fin p → 𝕜)),(1:𝕜)) by simp,map_smul,hv,smul_eq_mul] at he'
    rw [(mul_eq_zero.mp he').resolve_right hne]
    rfl
  obtain ⟨r,hr,hleft,hright⟩ := analytic_inverse_germ ht inj
  have hT : T (z,t) = (z,0) := Prod.ext rfl h0
  rw [hT] at hr hright
  have hbase := hleft.self_of_nhds
  rw [hT] at hbase
  have hz : AnalyticAt 𝕜 (fun u : (Fin p → 𝕜) => (u,(0:𝕜))) z :=
    analyticAt_id.prod analyticAt_const
  have hrz : AnalyticAt 𝕜 (fun u => r (u,0)) z := hr.comp (f := fun u => (u,0)) hz
  refine ⟨fun u => (r (u,0)).2,analyticAt_snd.comp (f := fun u => r (u,0)) hrz,
    congrArg Prod.snd hbase,?_,?_⟩
  · filter_upwards [hz.continuousAt.eventually hright] with u hu
    have h1 : (r (u,0)).1 = u := congrArg Prod.fst hu
    have h2 : F (r (u,0)) = 0 := congrArg Prod.snd hu
    exact (congrArg F (show (u,(r (u,0)).2) = r (u,0) from Prod.ext h1.symm rfl)).trans h2
  filter_upwards [hleft] with w hw he
  have hh : T w = (w.1,0) := Prod.ext rfl he
  rw [hh] at hw
  exact congrArg Prod.snd hw

end EAC.ResultI.StrictCone
end
