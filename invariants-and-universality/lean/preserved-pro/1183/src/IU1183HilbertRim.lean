module
public import IU1183HilbertMotion
public import IU1183ControlledScope
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

namespace Tube
/-- A small closed displacement in the Hilbert base can be undone
on the zero section while keeping the complement of the tube fixed. -/
theorem hilbert_section {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hx : MetricExtensor.{u} E)
    (b : E → E) (hb : IsClosedEmbedding b) (hu : ∀ y, ‖b y‖ = 1)
    (R : Set (E × E)) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ D : Set (E × E), (∀ y, D ∈ 𝓝 (y,y)) ∧
      ∀ a : E → E, IsClosedEmbedding a → (∀ y, (y,a y) ∈ D) →
        ∃ T : (E × E) ≃ₜ (E × E), (∀ y, T (a y,0) = (y,0)) ∧
          (∀ p, (p.1,(T p).1) ∈ R) ∧ (∀ p, 2 ≤ ‖p.2‖ → T p = p) := by
  obtain ⟨D,hD,f⟩ := hilbert_switch E R hR
  refine ⟨Prod.swap ⁻¹' D,fun y => continuous_swap.continuousAt (hD y),fun a ha hd => ?_⟩
  obtain ⟨r,hr,re⟩ := hx.retraction (hb.comp ha)
  obtain ⟨A,hA,eA,zA⟩ := bounded_shear b hb.continuous hu
  obtain ⟨B,hB,eB,zB⟩ := bounded_shear (b ∘ a) (hb.continuous.comp ha.continuous)
    (fun y => hu _)
  let l (z : E) := min 1 (max 0 (2-‖z‖))
  obtain ⟨L,_,eq,hc,off⟩ := f (a ∘ r) r (ha.continuous.comp hr) hr (fun z => hd (r z)) l
    (by unfold l; fun_prop) (fun _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩)
  refine ⟨(A.trans L).trans B.symm,?_,?_,?_⟩
  · intro y
    change B.symm (L (A (a y,0))) = _
    apply B.symm_apply_eq.mpr
    rw [eA,eB]
    have h : r (b (a y)) = y := re y
    have t := eq (b (a y)) (by unfold l; rw [hu]; norm_num)
    rw [Function.comp_apply,h] at t
    exact t
  · intro p
    have h (q) : (B.symm q).1 = q.1 := by simpa only [Homeomorph.apply_symm_apply] using
      (hB (B.symm q)).symm
    change (p.1,(B.symm (L (A p))).1) ∈ R
    rw [h]
    have hh : ((A p).1,(L (A p)).1) ∈ R := hc _
    rwa [hA p] at hh
  · intro p hp
    change B.symm (L (A p)) = _
    apply B.symm_apply_eq.mpr
    rw [zA p hp,zB p hp]
    exact off p (by unfold l; rw [max_eq_left (sub_nonpos.mpr hp),min_eq_right zero_le_one])

#print axioms hilbert_section

theorem hilbert_rim (I : Type u) [Infinite I]
    (R : Set (ℓ²(I,ℝ) × ℓ²(I,ℝ))) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    let E := ℓ²(I,ℝ)
    ∃ D : Set (E × E), (∀ y, D ∈ 𝓝 (y,y)) ∧
      ∀ a : E → E, IsClosedEmbedding a → (∀ y, (y,a y) ∈ D) →
      ∃ G : (E × MetricCone E) ≃ₜ (E × MetricCone E),
        (∀ p : E × E, G (Prod.map a Cone.rim p) = upper E E p) ∧
        (∀ p, (p.1,(G p).1) ∈ R) ∧ ∀ p, p.2.val.1 ≤ 1/3 → G p = p := by
  obtain ⟨σ⟩ := sphere_homeo I
  obtain ⟨L,hl,hd⟩ := collar_split I σ
  have hb := isClosed_sphere.isClosedEmbedding_subtypeVal.comp σ.isClosedEmbedding
  obtain ⟨D,hD,s⟩ := hilbert_section (hilbert_extensor I) _ hb
    (fun y => mem_sphere_zero_iff_norm.mp (σ y).property) R hR
  refine ⟨D,hD,fun a ha hh => ?_⟩
  obtain ⟨T,ht,hc,hf⟩ := s a ha hh
  exact collar_action L hl hd a R hR T ht hc hf
#print axioms hilbert_rim
end Tube
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

