module
public import StrictIrredundantChamber16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.Tropical
variable {E F J:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype J]

/-- Lifts an honest open signed chamber in the base onto any chosen linear
graph section. Reports the exact base wall equation, slope, transverse sign
and ambient tangent hyperplane for each retained nonredundant facet. -/
theorem graph_chamber_cell (p:E→L[ℝ]F) (j:F→L[ℝ]E) (inv:∀x,p (j x)=x)
    (a:J→F→L[ℝ]ℝ) (y:F) (neg:∀k,a k y<0):
    ∃P:Cell E,∃e:Fin P.m ↪ J, P.S=j.range ∧ P.o=j y ∧ P.Pure (F:=F) ∧
      P.carrier=j '' closure (strictChamber ⊤ a) ∧
      (∀k,P.a k=(a (e k)).comp p ∧ P.b k= -a (e k) y) ∧
      (∀x k,P.active x k ↔ a (e k) (p x)=0) ∧
      ∀k,P.tangent k=j '' (((a (e k)).ker:Set F)):=by
  let A:=fun k=>(a k).comp p
  have oy:j y∈strictChamber j.range A:=⟨⟨y,rfl⟩,fun k=>by simpa [A,inv] using neg k⟩
  obtain ⟨P,e,po,sp,norm,offset,carrier⟩:=chamber_cell j.range A (j y) oy
  have cj:Function.Injective j:=Function.LeftInverse.injective (g:=p) inv
  have Pu:P.Pure (F:=F):=by
    change Module.finrank ℝ P.S=_;rw [sp];exact LinearMap.finrank_range_of_inj cj
  have ch:weakChamber j.range A=j '' weakChamber ⊤ a:=by
    ext x;constructor
    · rintro ⟨⟨w,rfl⟩,all⟩;refine ⟨w,⟨Submodule.mem_top,fun k=>?_⟩,rfl⟩;simpa [A,inv] using all k
    · rintro ⟨w,⟨_,all⟩,rfl⟩;refine ⟨⟨w,rfl⟩,fun k=>?_⟩;simpa [A,inv] using all k
  have nn (k):P.a k=(a (e k)).comp p:=congrFun norm k
  have off (k):P.b k= -(a (e k) y):=by simpa [A,inv] using offset k
  refine ⟨P,e,sp,po,Pu,?_,fun k=>⟨nn k,off k⟩,?_,?_⟩
  · rw [carrier,chamber_closure _ _ oy,ch,chamber_closure _ _ (show y∈strictChamber ⊤ a from ⟨Submodule.mem_top,neg⟩)]
  · intro x k;change P.a k (x-P.o)=P.b k ↔ _
    rw [nn,po,off,ContinuousLinearMap.comp_apply,map_sub,inv,map_sub];constructor <;> intro h <;> linarith
  intro k;ext x;constructor
  · rintro ⟨xs,z⟩;rw [sp] at xs;obtain ⟨w,rfl⟩:=xs
    refine ⟨w,?_,rfl⟩
    change a (e k) w=0;rw [nn,ContinuousLinearMap.comp_apply] at z;change a (e k) (p (j w))=0 at z;rwa [inv] at z
  rintro ⟨w,hw,rfl⟩;constructor
  · rw [sp];exact ⟨w,rfl⟩
  rw [nn,ContinuousLinearMap.comp_apply,inv];exact hw
end EAC.Tropical
end
