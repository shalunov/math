module
public import Orbits
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

variable {r : ℝ} {P : Eqn}

theorem continuous_proj : Continuous (proj (P := P) (r := r)) :=
  continuous_fst.comp continuous_subtype_val

theorem local_proj (hm : P.Monic) (reg : ∀ z ∈ disk r, Regular P z) (q : locus P r)
    (hq : proj q ∈ disk r) :
    ∃ U ∈ 𝓝 q, IsOpenEmbedding (U.domRestrict proj) := by
  obtain ⟨s,hs,hi⟩ := inj_proj (q := q) (reg _ hq)
  let U := interior s ∩ proj ⁻¹' ball (0:ℂ) r
  have ho : IsOpen U := isOpen_interior.inter (isOpen_ball.preimage continuous_proj)
  have hmU : q ∈ U := ⟨mem_interior_iff_mem_nhds.mpr hs,hq.1⟩
  refine ⟨U,ho.mem_nhds hmU,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuous_proj.comp continuous_subtype_val,?_,IsOpenMap.of_nhds_le ?_⟩⟩
  · exact fun a b he => Subtype.ext (hi (interior_subset a.property.1) (interior_subset b.property.1) he)
  · intro a
    change 𝓝 (proj a.val) ≤ Filter.map (proj ∘ Subtype.val) (𝓝 a)
    rw [← Filter.map_map,ho.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact open_proj hm _ a.property.2

open Complex
theorem lift_to_sheet (reg : ∀ z ∈ disk r, Regular P z)
    (F : C(↥(H r),locus P r)) (he : ∀ v : H r, proj (F v) = exp v.val) :
    ∃ f, Sheet P r f ∧ ∀ v : H r, f v.val = (F v).val.2 := by
  classical
  let f := fun v => if h : v ∈ H r then (F ⟨v,h⟩).val.2 else 0
  have eq : ∀ v : H r, f v.val = (F v).val.2 := fun v => dite_eq_left v.property
  have hc : ContinuousOn f (H r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh : (H r).domRestrict f = fun v => (F v).val.2 := funext eq
    rw [hh]
    exact (continuous_subtype_val.comp F.continuous).snd
  have hv : ∀ v ∈ H r, val P (exp v) (f v) = 0 := by
    intro v hv
    rw [← show proj (F ⟨v,hv⟩) = exp v from he _,show f v = _ from eq ⟨v,hv⟩]
    exact (F _).property.2
  refine ⟨f,⟨?_,hv,fun v hv => dite_eq_right hv⟩,eq⟩
  intro v h
  have hh := (open_H r).mem_nhds h
  exact (smooth_lift (differentiableAt_exp) (hc.continuousAt hh)
    (Filter.eventually_of_mem hh hv) (reg _ ⟨h,exp_ne_zero _⟩ _ (hv v h))).differentiableWithinAt

end Branch
end EAC.ResultI
end
