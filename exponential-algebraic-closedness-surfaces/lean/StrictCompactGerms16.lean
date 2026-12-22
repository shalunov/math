module
public import StrictNearestRoot16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow

/-- The ultrafilter criterion is a genuine finite cover, not just an
individual chart for each approaching curve. -/
theorem finite_neighborhood_bank {X ι:Type*} (l:Filter X) (S:ι→Set X)
    (lifts:∀F:Ultrafilter X,(F:Filter X)≤l→∃i,S i∈F):
    ∃T:Finset ι,(⋃i∈T,S i)∈l:=by
  classical
  by_contra! missing
  let k:=⨅i,𝓟 (S i)ᶜ
  have nb:NeBot (l⊓k):=by
    apply (l.basis_sets.inf_basis_neBot_iff (hasBasis_iInf_principal_finite (fun i=>(S i)ᶜ))).mpr
    intro q hq T ht
    by_contra bad
    apply missing ht.toFinset
    apply mem_of_superset hq
    intro x hx
    by_contra no
    apply bad
    refine ⟨x,hx,mem_iInter.mpr (fun i=>mem_iInter.mpr (fun hi eq=>no ?_))⟩
    exact mem_iUnion₂.mpr ⟨i,ht.mem_toFinset.mpr hi,eq⟩
  let F:=Ultrafilter.of (l⊓k)
  have sub:(F:Filter X)≤l⊓k:=Ultrafilter.of_le _
  obtain ⟨i,hit⟩:=lifts F (sub.trans inf_le_left)
  have avoid:(S i)ᶜ∈F:=le_principal_iff.mp ((sub.trans inf_le_right).trans (iInf_le _ i))
  exact (Ultrafilter.compl_mem_iff_notMem.mp avoid) hit

/-- Sufficient atlas interface for an arbitrary family of compact smooth
patches: every infinitesimal sample has a convergent lift on the same index
set. Consequently any chosen local source neighborhoods already yield finitely
many charts covering a *whole* neighborhood in the target. -/
theorem proper_germs_finite {X Z ι:Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (p:X) (origin:Z) (chart:ι→Z→X)
    (lift:∀F:Ultrafilter X,(F:Filter X)≤𝓝 p→∃i,∃z:X→Z,Tendsto z F (𝓝 origin) ∧
      (fun x=>chart i (z x))=ᶠ[F]id)
    (U:ι→Set Z) (hu:∀i,U i∈𝓝 origin):
    ∃T:Finset ι,(⋃i∈T,chart i '' U i)∈𝓝 p:=by
  apply finite_neighborhood_bank
  intro F f
  obtain ⟨i,z,t,e⟩:=lift F f
  refine ⟨i,?_⟩
  filter_upwards [t.eventually (hu i),e] with x h eq
  exact ⟨z x,h,eq⟩

end EAC.ResultI.Toric16.Blow
end
