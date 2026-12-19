module
public import Realization
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

variable {Y L : Type} [TopologicalSpace Y] [Field L] [Algebra ℂ L] {n : ℕ} {x : Fin n → L}

theorem open_map_ne {C : Set Y} (hC : IsOpen C) (p : C) :
    Filter.map (Subtype.val : C → Y) (𝓝[≠] p) = 𝓝[≠] p.val := by
  have he : {p}ᶜ = (Subtype.val : C → Y) ⁻¹' {p.val}ᶜ := by ext; simp [Subtype.ext_iff]
  rw [nhdsWithin,he,Filter.map_inf_principal_preimage,hC.isOpenEmbedding_subtypeVal.map_nhds_eq]
  rfl

/-- Restrict the realization to a clopen connected component. The exact
punctured-neighborhood identity, not just continuity, descends. -/
theorem component (M : FunctionCurve Y L x)
    [T1Space Y] [CompactSpace Y] [LocallyConnectedSpace Y] (y : Y) : Realized x := by
  classical
  let C := connectedComponent y
  have ho : IsOpen C := isOpen_connectedComponent
  have hc : IsCompact C := isClosed_connectedComponent.isCompact
  let U (p : C) (z : ℂ) : C := if h : M.u p.val z ∈ C then ⟨_,h⟩ else p
  have E (p : C) : Subtype.val ∘ U p =ᶠ[𝓝 (0:ℂ)] M.u p.val := by
    have ht : Tendsto (M.u p.val) (𝓝 0) (𝓝 p.val) := by
      rw [Tendsto,← pure_sup_nhdsNE,Filter.map_sup,Filter.map_pure,M.center,M.at_zero,pure_sup_nhdsNE]
    filter_upwards [ht (ho.mem_nhds p.property)] with z hz
    exact congrArg Subtype.val (show U p z = (⟨M.u p.val z,hz⟩ : C) from dite_eq_left hz)
  have loc (p : C) : ∀ᶠ z in 𝓝 (0:ℂ), Filter.map (U p) (𝓝[≠] z) = 𝓝[≠] (U p z) := by
    filter_upwards [(E p).eventuallyEq_nhds,M.localMap p.val] with z he hz
    apply (Filter.map_inj (Subtype.val_injective (p := fun a => a ∈ C))).mp
    rw [Filter.map_map,Filter.map_congr (he.filter_mono nhdsWithin_le_nhds),hz,open_map_ne ho,
      ← he.eq_of_nhds]
    rfl
  refine ⟨C,inferInstance,isCompact_iff_compactSpace.mp hc,inferInstance,
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent,⟨{
      u := U, center := fun p => Subtype.ext ((E p).eq_of_nhds.trans (M.center _)),localMap := loc,
      ev := fun f p => M.ev f p.val, mer := ?_, const := ?_, plus := ?_, times := ?_,simple := ?_ }⟩⟩
  · intro p f
    exact (M.mer p.val f).congr (((E p).symm.fun_comp (M.ev f)).filter_mono nhdsWithin_le_nhds)
  · intro p c
    have h := M.const p.val c
    rw [← open_map_ne ho p,eventually_map] at h
    exact h
  · intro p f g
    have h := M.plus p.val f g
    rw [← open_map_ne ho p,eventually_map] at h
    exact h
  · intro p f g
    have h := M.times p.val f g
    rw [← open_map_ne ho p,eventually_map] at h
    exact h
  · intro p
    obtain ⟨s,hs,hi⟩ := M.simple p.val
    refine ⟨_,inter_mem hs ((E p).filter_mono nhdsWithin_le_nhds),?_⟩
    intro z hz w hw he
    apply hi hz.1 hw.1
    funext i
    dsimp only
    rw [← show (U p z).val = _ from hz.2,← show (U p w).val = _ from hw.2]
    exact congrFun he i

theorem realize {t u : L} (D : Presentation t u) : Realized ![t,u] := by
  obtain ⟨S⟩ := make_system D.monic D.positive D.irr
  let := S.topology
  have := S.t1
  have := S.compact
  have := S.locally_connected
  exact component (D.curve S) (Classical.choice S.nonempty)

end Branch

open IntermediateField in
theorem plane_model : PlaneModel := by
  intro L _ _ t u ht hf hu
  obtain ⟨v,⟨D⟩⟩ := Branch.integral_plane ht hf hu
  apply (Branch.realize D).regenerate
  rw [Matrix.range_cons,Matrix.range_cons,Matrix.range_empty,union_empty,singleton_union]
  exact Branch.pair_gen hu

end EAC.ResultI
end
