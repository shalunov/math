module
public import IU1183Localized
public import IU1183Shear
public import IU1183ShiftReindex
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

variable {Y : Type u} [TopologicalSpace Y]

theorem RecognitionData.unit_code (h : RecognitionData.{w} Y)
    (e : BoundaryHilbert Y ≃ₜ sphere (0 : BoundaryHilbert Y) 1) :
    ∃ b : Y → BoundaryHilbert Y, IsClosedEmbedding b ∧ (∀ y, ‖b y‖ = 1) := by
  obtain ⟨I,_,hi,_,f,hf,_⟩ := h.retract
  obtain ⟨σ⟩ := Cardinal.eq.mp (hi.trans (Cardinal.mk_ord_toType _).symm)
  let g := (l2_reindex σ).trans e
  refine ⟨fun y => (g (f y)).val,
    isClosed_sphere.isClosedEmbedding_subtypeVal.comp (g.isClosedEmbedding.comp hf),fun y => ?_⟩
  exact mem_sphere_zero_iff_norm.mp (g (f y)).property

namespace Tube
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Extend the graph identification on the entire zero section. Write a
unit code for the input, use the code to move its base, then erase the
code using the new base. Both vertical shears and the intervening switch
are stationary outside radius two. -/
theorem zero_section (hy : LocalMotion Y) (hx : MetricExtensor.{v} Y)
    (b : Y → E) (hb : IsClosedEmbedding b) (hu : ∀ y, ‖b y‖ = 1)
    (R : Set (Y × Y)) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ D : Set (Y × Y), (∀ y, D ∈ 𝓝 (y,y)) ∧
      ∀ a : Y → Y, IsClosedEmbedding a → (∀ y, (y,a y) ∈ D) →
        ∃ T : (Y × E) ≃ₜ (Y × E), (∀ y, T (a y,0) = (y,0)) ∧
          (∀ p, (p.1,(T p).1) ∈ R) ∧ (∀ p, 2 ≤ ‖p.2‖ → T p = p) := by
  obtain ⟨D,hD,f⟩ := hy R hR
  refine ⟨D,hD,fun a ha hd => ?_⟩
  obtain ⟨M,hM,hi,he,hz,hc⟩ := f a ha.continuous hd
  obtain ⟨r,hr,re⟩ := hx.retraction (hb.comp ha)
  obtain ⟨A,hA,eA,zA⟩ := bounded_shear b hb.continuous hu
  obtain ⟨B,hB,eB,zB⟩ := bounded_shear (b ∘ a) (hb.continuous.comp ha.continuous)
    (fun y => hu _)
  let F (p : Y × E) := (M (r p.2) (2-‖p.2‖) p.1,p.2)
  have hF : Continuous F :=
    (hM.comp ((hr.comp continuous_snd).prodMk
      ((continuous_const.sub continuous_snd.norm).prodMk continuous_fst))).prodMk continuous_snd
  have hf : Involutive F := fun p => Prod.ext (hi _ _ _) rfl
  let L : (Y × E) ≃ₜ (Y × E) :=
    { toFun := F, invFun := F, left_inv := hf, right_inv := hf,
      continuous_toFun := hF, continuous_invFun := hF }
  refine ⟨(A.trans L).trans B.symm,?_,?_,?_⟩
  · intro y
    change B.symm (L (A (a y,0))) = _
    apply B.symm_apply_eq.mpr
    rw [eA,eB]
    have h : r (b (a y)) = y := re y
    change (M (r (b (a y))) (2-‖b (a y)‖) (a y),b (a y)) = (y,b (a y))
    rw [h,hu,show (2:ℝ)-1 = 1 by norm_num,he]
  · intro p
    have h (q) : (B.symm q).1 = q.1 := by simpa only [Homeomorph.apply_symm_apply] using
      (hB (B.symm q)).symm
    change (p.1,(B.symm (L (A p))).1) ∈ R
    rw [h]
    have hh : ((A p).1,(L (A p)).1) ∈ R := hc _ _ _
    rwa [hA p] at hh
  · intro p hp
    change B.symm (L (A p)) = _
    apply B.symm_apply_eq.mpr
    rw [zA p hp,zB p hp]
    exact Prod.ext (hz _ _ _ (sub_nonpos.mpr hp)) rfl

#print axioms zero_section
end Tube
#print axioms RecognitionData.unit_code
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

