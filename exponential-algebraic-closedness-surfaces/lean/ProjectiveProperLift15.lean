module
public import ProjectivePivotComponent15
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.LocalAtTarget
@[expose] public section
noncomputable section
open Set TopologicalSpace Topology
namespace EAC.ResultI.Pivot15
variable {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Noetherianity is needed upstairs only. The images of the actual finitely
many irreducible components are closed under the proper map; one must contain
the requested maximal component downstairs and hence equal it. -/
theorem covers_component [NoetherianSpace X] {f:X→Y} (hf:Continuous f) (closed:IsClosedMap f)
    (sur:Function.Surjective f) {D:Set Y} (hD:D∈irreducibleComponents Y) :
    ∃C∈irreducibleComponents X,f '' C=D := by
  classical
  let S:=irreducibleComponents X
  let T:=(fun C:Set X=>f '' C) '' S
  have fin:T.Finite:=NoetherianSpace.finite_irreducibleComponents.image _
  have cT (W:Set Y) (hw:W∈T):IsClosed W:=by
    obtain ⟨C,hC,rfl⟩:=hw;exact closed _ (isClosed_of_mem_irreducibleComponents C hC)
  have cov:D⊆⋃₀T:=by
    intro y _;obtain ⟨x,rfl⟩:=sur y
    exact ⟨f '' irreducibleComponent x,⟨_,irreducibleComponent_mem_irreducibleComponents x,rfl⟩,x,mem_irreducibleComponent,rfl⟩
  obtain ⟨W,hw,inc⟩:=isIrreducible_iff_sUnion_isClosed.mp hD.1 fin.toFinset
    (fun W w=>cT W (fin.mem_toFinset.mp w)) (fin.coe_toFinset.symm ▸ cov)
  obtain ⟨C,hC,rfl⟩:=fin.mem_toFinset.mp hw
  exact ⟨C,hC,Subset.antisymm (hD.2 (hC.1.image f hf.continuousOn) inc) inc⟩

/-- Restrict to the full inverse image of the desired boundary before taking
components. Surjectivity follows already from density of a birational isomorphism
locus and closedness; no arbitrary lift or generic section is assumed. -/
theorem covers_relative_component [NoetherianSpace X] {f:X→Y} (hf:Continuous f)
    (closed:IsClosedMap f) (dense:DenseRange f) (Z:Set Y) {D:Set Z} (hD:D∈irreducibleComponents Z):
    ∃C∈irreducibleComponents (f ⁻¹' Z),Z.restrictPreimage f '' C=D := by
  have ran:IsClosed (range f):=by simpa using closed univ isClosed_univ
  have sur:Function.Surjective f:=range_eq_univ.mp (ran.closure_eq ▸ dense.closure_eq)
  apply covers_component hf.restrictPreimage (closed.restrictPreimage Z) _ hD
  rintro ⟨y,hy⟩;obtain ⟨x,rfl⟩:=sur y;exact ⟨⟨x,hy⟩,rfl⟩

end EAC.ResultI.Pivot15
end
