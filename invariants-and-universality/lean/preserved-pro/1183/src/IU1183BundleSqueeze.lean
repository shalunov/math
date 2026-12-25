module
public import IU1183BottomControl
public import IU1183Squeeze
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Bundle
universe u v w
set_option maxHeartbeats 1200000
variable {Y : Type u} [MetricSpace Y] {X : Type v} [MetricSpace X]
    {E : Type w} [NormedAddCommGroup E]

/-- Extend an action on the outer and cone coordinates while leaving
the intermediate coordinate unchanged. -/
def act (Y : Type u) [MetricSpace Y] (G : (X × MetricCone E) ≃ₜ (X × MetricCone E)) :
    (X × Y × MetricCone E) ≃ₜ (X × Y × MetricCone E) where
  toFun p := ((G (p.1,p.2.2)).1,p.2.1,(G (p.1,p.2.2)).2)
  invFun p := ((G.symm (p.1,p.2.2)).1,p.2.1,(G.symm (p.1,p.2.2)).2)
  left_inv p := by simp only [Prod.mk.eta,G.symm_apply_apply]
  right_inv p := by simp only [Prod.mk.eta,G.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem act_fixed {G : (X × MetricCone E) ≃ₜ (X × MetricCone E)}
    (fix : ∀ p, p.2.val.1 ≤ 1/3 → G p = p)
    (p : X × Y × MetricCone E) (hp : p.2.2.val.1 ≤ 1/3) : act Y G p = p := by
  change ((G (p.1,p.2.2)).1,p.2.1,(G (p.1,p.2.2)).2) = p
  rw [fix _ hp]

variable [NormedSpace ℝ E]

/-- Squeeze the full inverse image of A under deletion of the middle
coordinate. The allowable final height depends on both base coordinates. -/
theorem squeeze (A : Set (X × MetricCone E)) (hA : IsClosed A)
    (miss : ∀ x t, (x,Cone.rim t) ∉ A) (ε : X × Y → ℝ) (ce : Continuous ε)
    (pe : ∀ z, 0 < ε z) (N O : Set X) (cn : IsClosed N) (ho : IsOpen O)
    (no : N ⊆ O) (ha : A ⊆ N ×ˢ univ) :
    ∃ H : (X × Y × MetricCone E) ≃ₜ (X × Y × MetricCone E),
      (∀ p, (H p).1 = p.1) ∧
      (∀ p, (p.1,p.2.2) ∈ A → (H p).2.2.val.1 ≤ ε ((H p).1,(H p).2.1)) ∧
      (∀ p, p.1 ∉ O → H p = p) ∧ ∀ x y, H (x,y,coneVertex E) = (x,y,coneVertex E) := by
  let B := (fun p : (X × Y) × MetricCone E => (p.1.1,p.2)) ⁻¹' A
  have cb : IsClosed B := hA.preimage (continuous_fst.fst.prodMk continuous_snd)
  obtain ⟨F,hF,hs,off,low⟩ := squeeze_closed B cb (fun z t => miss z.1 t) ε ce pe
    (N ×ˢ univ) (O ×ˢ univ) (cn.prod isClosed_univ) (ho.prod isOpen_univ)
    (fun _ h => ⟨no h.1,h.2⟩) (fun _ h => ⟨⟨(ha h).1,mem_univ _⟩,mem_univ _⟩)
  let L := Homeomorph.prodAssoc X Y (MetricCone E)
  let H := (L.symm.trans F).trans L
  refine ⟨H,fun p => congrArg (fun z : X × Y => z.1) (hF (L.symm p)),?_,?_,?_⟩
  · intro p hp
    change (F (L.symm p)).2.val.1 ≤ ε (F (L.symm p)).1
    rw [hF]
    exact (hs (L.symm p) hp).le
  · intro p hp
    exact (congrArg L (off (L.symm p) (fun h => hp h.1))).trans (L.apply_symm_apply p)
  · intro x y
    let p := ((x,y),coneVertex E)
    have hz : (F p).2.val.1 ≤ 0 := low p
    have e : F p = p := Prod.ext (hF _) (Subtype.ext
      (dist_eq_zero.mp (le_antisymm ((Cone.vertex_dist _).trans_le hz) dist_nonneg)))
    exact congrArg L e

#print axioms act
#print axioms act_fixed
#print axioms squeeze
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Bundle
end
