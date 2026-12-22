module
public import StrictAtlasGluing15
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {I M:Type} [Fintype I] [TopologicalSpace M] {d n:ℕ}
abbrev Chart (M:Type) [TopologicalSpace M] (d:ℕ) := OpenPartialHomeomorph M (E d)
def weight (e:Chart M d) (ρ:M→ℂ) (x:E d):ℂ := e.target.indicator (ρ ∘ e.symm) x
theorem weight_at (e:Chart M d) (ρ:M→ℂ) {x} (hx:x∈e.target) :
    weight e ρ =ᶠ[𝓝 x] ρ ∘ e.symm := by
  filter_upwards [e.open_target.mem_nhds hx] with y hy;exact indicator_of_mem hy _
theorem weight_zero (e:Chart M d) (ρ:M→ℂ) {x} (hx:x∉e.target):weight e ρ x=0:=indicator_of_notMem hx _
theorem weight_ae (e:Chart M d) (ρ:M→ℂ) (hc:Continuous ρ):AEStronglyMeasurable (weight e ρ) volume := by
  classical
  apply Measurable.aestronglyMeasurable
  exact (hc.comp_continuousOn e.continuousOn_symm).measurable_piecewise continuous_zero.continuousOn e.open_target.measurableSet
theorem weight_compact [CompactSpace M] (e:Chart M d) (ρ:M→ℂ) (sub:tsupport ρ⊆e.source) :
    tsupport (weight e ρ) ⊆ e '' tsupport ρ ∧ IsCompact (e '' tsupport ρ) := by
  have hk := (isClosed_tsupport ρ).isCompact.image_of_continuousOn (e.continuousOn.mono sub)
  refine ⟨closure_minimal ?_ hk.isClosed,hk⟩
  intro x hx
  by_cases ht:x∈e.target
  · refine ⟨e.symm x,subset_tsupport _ ?_,e.right_inv ht⟩
    simpa [weight,ht,Function.mem_support] using hx
  · exact False.elim (hx (weight_zero e ρ ht))

theorem flux_of_zero {P:Matrix (Fin (d+1)) (Fin n) ℂ} {g:Fin n→E d→ℂ} {ψ:E d→ℂ} {x:E d}
    (hz:ψ=ᶠ[𝓝 x] fun _=>0):testedFlux ψ P g x=0:=by
  have de:=hz.fderiv_eq (𝕜:=ℝ)
  rw [show fderiv ℝ (fun _:E d=>(0:ℂ)) x=0 from fderiv_const_apply _] at de
  simp [testedFlux,dZ,de]
theorem zero_near_of_not_tsupport {X:Type} [TopologicalSpace X] {f:X→ℂ} {x:X} (h:x∉tsupport f):
    f=ᶠ[𝓝 x] fun _=>0:=by
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
  exact Function.notMem_support.mp (mt (fun q:y∈Function.support f=>subset_tsupport f q) hy)
theorem weight_transport (ei ej:Chart M d) (ρ:M→ℂ) {x:E d} (xj:x∈ej.target) (xi:ej.symm x∈ei.source):
    weight ej ρ=ᶠ[𝓝 x] weight ei ρ ∘ (ei ∘ ej.symm) := by
  filter_upwards [ej.open_target.mem_nhds xj, (ej.continuousAt_symm xj) (ei.open_source.mem_nhds xi)] with y hy hx
  simp [weight,hy,ei.left_inv hx,ei.map_source hx]
def common (ei ej:Chart M d) (R:Set M) : Set (E d) := ei.target ∩ ei.symm ⁻¹' (ej.source ∩ R)
theorem common_open (ei ej:Chart M d) {R:Set M} (hr:IsOpen R):IsOpen (common ei ej R):=by
  rw [common,←ei.image_source_inter_eq'];exact ei.isOpen_image_source_inter (ej.open_source.inter hr)
theorem common_image (ei ej:Chart M d) (R:Set M) :
    (ej ∘ ei.symm) '' common ei ej R = common ej ei R := by
  ext x;constructor
  · rintro ⟨y,⟨hy,hs,hR⟩,rfl⟩
    exact ⟨ej.map_source hs,by simpa [ej.left_inv hs] using ei.map_target hy,by simpa [ej.left_inv hs] using hR⟩
  rintro ⟨hx,hi,hr⟩
  exact ⟨ei (ej.symm x),⟨ei.map_source hi,by simpa [ei.left_inv hi] using ej.map_target hx,by simpa [ei.left_inv hi] using hr⟩,by simp [hi,ej.right_inv hx]⟩
theorem common_inj (ei ej:Chart M d) (R:Set M):InjOn (ej ∘ ei.symm) (common ei ej R):=by
  intro x hx y hy eq;exact ei.symm.injOn hx.1 hy.1 (ej.injOn hx.2.1 hy.2.1 eq)
end EAC.ResultI.StrictCone.Atlas15
end
