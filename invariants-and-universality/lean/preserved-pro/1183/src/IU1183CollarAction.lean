module
public import IU1183CollarSplit
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

namespace Tube
open Cone
variable {Y : Type u} [TopologicalSpace Y]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Keep the free coordinate of the upper slice, apply the section
homeomorphism to the base and normal coordinate, then return to the cone. -/
theorem collar_action
    (L : Positive E ≃ₜ (E × E)) (hl : ∀ h, L ⟨rim h,zero_lt_one⟩ = (h,0))
    (hd : ∀ q : Positive E, q.val.val.1 ≤ 1/3 → 2 ≤ ‖(L q).2‖)
    (a : Y → Y) (R : Set (Y × Y)) (hR : ∀ y, R ∈ 𝓝 (y,y))
    (T : (Y × E) ≃ₜ (Y × E)) (ht : ∀ y, T (a y,0) = (y,0))
    (hc : ∀ p, (p.1,(T p).1) ∈ R) (hf : ∀ p : Y × E, 2 ≤ ‖p.2‖ → T p = p) :
    ∃ G : (Y × MetricCone E) ≃ₜ (Y × MetricCone E),
      (∀ p : Y × E, G (Prod.map a rim p) = upper Y E p) ∧
      (∀ p, (p.1,(G p).1) ∈ R) ∧ ∀ p : Y × MetricCone E, p.2.val.1 ≤ 1/3 → G p = p := by
  let C : (Y × Positive E) ≃ₜ E × (Y × E) :=
    { toFun := fun p => ((L p.2).1,p.1,(L p.2).2)
      invFun := fun p => (p.2.1,L.symm (p.1,p.2.2))
      left_inv := by intro p; simp only [Prod.mk.eta,Homeomorph.symm_apply_apply]
      right_inv := by intro p; simp only [Homeomorph.apply_symm_apply,Prod.mk.eta]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let F := (C.trans ((Homeomorph.refl _).prodCongr T)).trans C.symm
  have fx (q : Y × Positive E) (h : q.2.val.val.1 ≤ 1/3) : F q = q := by
    have hh : T (C q).2 = (C q).2 := hf _ (hd _ h)
    change C.symm ((C q).1,T (C q).2) = q
    rw [hh,Prod.mk.eta,Homeomorph.symm_apply_apply]
  refine ⟨extendHomeo F fx,?_,?_,extend_small F fx⟩
  · rintro ⟨y,h⟩
    let z : Positive E := ⟨rim h,zero_lt_one⟩
    have he : F (a y,z) = (y,z) := by
      apply C.injective
      change C (C.symm ((L z).1,T (a y,(L z).2))) = ((L z).1,y,(L z).2)
      rw [Homeomorph.apply_symm_apply,show L z = _ from hl h,ht y]
    change Tube.extend F (incl (a y,z)) = incl (y,z)
    rw [extend_incl,he]
  · intro p
    by_cases hp : 0 < p.2.val.1
    · let q : Y × Positive E := (p.1,⟨p.2,hp⟩)
      change (p.1,(Tube.extend F (incl q)).1) ∈ R
      rw [extend_incl]
      exact hc (C q).2
    · change (p.1,(Tube.extend F p).1) ∈ R
      rw [extend_small F fx p (by linarith)]
      exact mem_of_mem_nhds (hR p.1)
#print axioms collar_action
end Tube
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

