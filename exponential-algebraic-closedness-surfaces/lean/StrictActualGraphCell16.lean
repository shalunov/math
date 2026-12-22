module
public import StrictGraphChamberCell16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.Tropical.Cell
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Lift a single already chosen irredundant base cell. All its branches
retain the very same index set of genuine facets. -/
def graph (C:Cell F) (p:E→L[ℝ]F) (j:F→L[ℝ]E) (inv:∀x,p (j x)=x):Cell E where
  o:=j C.o; S:=C.S.map j.toLinearMap; m:=C.m
  a:=fun k=>(C.a k).comp p
  b:=C.b;pos:=C.pos
  facet:=by
    intro k;obtain ⟨v,vs,eq,other⟩:=C.facet k
    exact ⟨j v,⟨v,vs,rfl⟩,by simpa [inv] using eq,fun l ne=>by simpa [inv] using other l ne⟩
variable (C:Cell F) (p:E→L[ℝ]F) (j:F→L[ℝ]E) (inv:∀x,p (j x)=x)
theorem graph_carrier:(C.graph p j inv).carrier=j '' C.carrier:=by
  ext x;constructor
  · rintro ⟨⟨y,ys,eq⟩,le⟩
    change j y=x-j C.o at eq
    have xl:x=j (y+C.o):=by rw [map_add,eq,sub_add_cancel]
    refine ⟨y+C.o,⟨by simpa using ys,fun k=>?_⟩,xl.symm⟩
    simpa [graph,xl,←map_sub,inv] using le k
  · rintro ⟨y,⟨ys,le⟩,rfl⟩
    refine ⟨⟨y-C.o,ys,map_sub ..⟩,fun k=>?_⟩
    simpa [graph,←map_sub,inv] using le k
theorem graph_active (y:F) (k:Fin C.m):
    (C.graph p j inv).active (j y) k ↔ C.active y k:=by
  simp only [active,graph,ContinuousLinearMap.comp_apply,←map_sub,inv]
theorem graph_wall (y:F) (k:Fin C.m):
    (C.graph p j inv).Wall (j y) k ↔ C.Wall y k:=by
  simp only [Wall,C.graph_active,graph_carrier,Set.mem_image]
  have inj:Function.Injective j:=Function.LeftInverse.injective (g:=p) inv
  constructor
  · rintro ⟨⟨z,zc,eq⟩,h⟩;exact ⟨inj eq ▸ zc,h.1,fun l hl=>h.2 l ((C.graph_active p j inv y l).mpr hl)⟩
  rintro ⟨hy,h⟩;exact ⟨⟨y,hy,rfl⟩,h.1,fun l hl=>h.2 l ((C.graph_active p j inv y l).mp hl)⟩
theorem graph_tangent (k:Fin C.m):
    (C.graph p j inv).tangent k=j '' C.tangent k:=by
  ext x;constructor
  · rintro ⟨⟨y,ys,rfl⟩,az⟩;refine ⟨y,⟨ys,?_⟩,rfl⟩;simpa [graph,inv] using az
  rintro ⟨y,⟨ys,az⟩,rfl⟩;exact ⟨⟨y,ys,rfl⟩,by simpa [graph,inv] using az⟩
theorem graph_pure [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] (full:C.S=⊤):
    (C.graph p j inv).Pure (F:=F):=by
  change Module.finrank ℝ (C.S.map j.toLinearMap)=_;rw [full,Submodule.map_top]
  exact LinearMap.finrank_range_of_inj (Function.LeftInverse.injective (g:=p) inv)
end EAC.Tropical.Cell
end
