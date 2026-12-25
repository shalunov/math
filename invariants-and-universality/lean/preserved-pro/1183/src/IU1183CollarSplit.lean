module
public import IU1183ConeCollar
public import IU1183ShiftHalf
public import IU1183Radial
public import IU1183Section
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

namespace Tube
open Cone
/-- Chart on the positive cone. The entire upper face becomes a zero
section. Depth gives a uniform bound keeping any action supported at
normal radius below two away from the vertex. -/
theorem collar_split (I : Type u) [Infinite I]
    (σ : ℓ²(I,ℝ) ≃ₜ sphere (0 : ℓ²(I,ℝ)) 1) :
    ∃ L : Positive ℓ²(I,ℝ) ≃ₜ (ℓ²(I,ℝ) × ℓ²(I,ℝ)),
      (∀ h, L ⟨rim h,zero_lt_one⟩ = (h,0)) ∧
      ∀ q, q.val.val.1 ≤ 1/3 → 2 ≤ ‖(L q).2‖ := by
  obtain ⟨e,er,ed⟩ := positive_cone ℓ²(I,ℝ)
  obtain ⟨u,ur,ud⟩ := half_split I
  obtain ⟨l,lr,ld⟩ := radial_half σ
  let L := (e.trans u).trans ((Homeomorph.refl _).prodCongr l)
  refine ⟨L,fun h => ?_,fun q hq => ?_⟩
  · change ((u (e _)).1,l (u (e _)).2) = _
    rw [er,ur]
    exact Prod.ext rfl lr
  · refine le_trans ?_ (ld (u (e q)).2)
    rw [ud,ed]
    have h : 3 ≤ q.val.val.1⁻¹ := (le_inv_comm₀ (by norm_num : (0:ℝ) < 3) q.property).mpr
      (by simpa only [one_div] using hq)
    linarith

variable {Y : Type u} [TopologicalSpace Y]
  {E : Type v} [NormedAddCommGroup E]

def incl (p : Y × Positive E) : Y × MetricCone E := (p.1,p.2.val)
theorem incl_continuous : Continuous (incl (Y := Y) (E := E)) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

def extend (T : (Y × Positive E) ≃ₜ (Y × Positive E)) (p : Y × MetricCone E) :=
  if h : 0 < p.2.val.1 then incl (T (p.1,⟨p.2,h⟩)) else p

theorem extend_incl (T : (Y × Positive E) ≃ₜ (Y × Positive E)) (p : Y × Positive E) :
    extend T (incl p) = incl (T p) := dite_eq_left p.2.property

theorem extend_small (T : (Y × Positive E) ≃ₜ (Y × Positive E))
    (hf : ∀ q : Y × Positive E, q.2.val.val.1 ≤ 1/3 → T q = q)
    (p : Y × MetricCone E) (hp : p.2.val.1 ≤ 1/3) : extend T p = p := by
  unfold extend
  split
  · rw [hf _ hp]; rfl
  · rfl

theorem extend_continuous (T : (Y × Positive E) ≃ₜ (Y × Positive E))
    (hf : ∀ q : Y × Positive E, q.2.val.val.1 ≤ 1/3 → T q = q) : Continuous (extend T) := by
  let A := {p : Y × MetricCone E | 0 < p.2.val.1}
  have ht : Continuous (fun p : Y × MetricCone E => p.2.val.1) :=
    (continuous_subtype_val.comp continuous_snd).fst
  have ho : IsOpen A := isOpen_lt continuous_const ht
  have c : ContinuousOn (extend T) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let r (p : A) : Y × Positive E := (p.val.1,⟨p.val.2,p.property⟩)
    have hr : Continuous r :=
      continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
    exact (incl_continuous.comp (T.continuous.comp hr)).congr fun p =>
      (extend_incl T (r p)).symm
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : 0 < p.2.val.1
  · exact (c p h).continuousAt (ho.mem_nhds h)
  · have hp : p.2.val.1 < 1/3 := by linarith
    exact continuousAt_id.congr (by
      filter_upwards [(isOpen_lt ht (continuous_const (y := (1:ℝ)/3))).mem_nhds hp] with q hq
      exact (extend_small T hf q (le_of_lt hq)).symm)

theorem extend_inv (T : (Y × Positive E) ≃ₜ (Y × Positive E)) :
    LeftInverse (extend T.symm) (extend T) := by
  intro p
  by_cases h : 0 < p.2.val.1
  · let q : Y × Positive E := (p.1,⟨p.2,h⟩)
    change extend T.symm (extend T (incl q)) = incl q
    rw [extend_incl,extend_incl,Homeomorph.symm_apply_apply]
  · simp only [extend,dite_eq_right h]

def extendHomeo (T : (Y × Positive E) ≃ₜ (Y × Positive E))
    (hf : ∀ q : Y × Positive E, q.2.val.val.1 ≤ 1/3 → T q = q) : (Y × MetricCone E) ≃ₜ (Y × MetricCone E) where
  toFun := extend T
  invFun := extend T.symm
  left_inv := extend_inv T
  right_inv := extend_inv T.symm
  continuous_toFun := extend_continuous T hf
  continuous_invFun := extend_continuous T.symm fun q h => T.symm_apply_eq.mpr (hf q h).symm

#print axioms collar_split
#print axioms extendHomeo
end Tube
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

