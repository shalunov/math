module
public import TropicalFibreFacets15
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
namespace EAC.ResultI.StrictCone
variable {n d k:ℕ}

theorem generic_fixed_facet_lifting {V W:Set (Point (d+2))} {R} (fib:FiberModel V R W)
    (P:Rows k (d+2)) (pi:Indep P) (dom:Dominant W (fun p=>monMap P p.2)) :
    ∃Z:Set (Point (d+2)),∃b:Vec k,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧ (∀p∈Z, monMap P p.2=b) ∧
    ∀F:Submodule ℝ (WeightCone (d+2)), finrank ℝ F+k=d → F≤(realRows P).ker →
    ∀U:Set F, IsOpen U → U.Nonempty → (∀x∈U,(x:WeightCone (d+2))∈Trop Z) →
    ∃D:Rows 2 (d+2), Indep D ∧ (RegularFlat W D).Nonempty ∧
      Function.Surjective (fun z:(realRows D).ker=>realRows P z.val) ∧
      (realRows D).ker ⊓ (realRows P).ker=F := by
  apply with_generic fib.irred
  intro K _ _ _ q hq
  let t:=genericCharacter fib.closed hq
  let A:=IntermediateField.adjoin ℂ (range (fun i=>t.val (P i)))
  obtain ⟨Z,b,zc,zi,sub,fix,equal⟩:=generic_character_fibre fib.closed hq P dom
  refine ⟨Z,b,zc,zi,sub,fix,?_⟩
  intro F fr inside U op non patch
  apply lift_relative_facet fib hq P pi dom A (fun i=>IntermediateField.subset_adjoin ℂ _ (mem_range_self i)) F fr inside U op non
  intro x hx;exact equal ▸ patch x hx

end EAC.ResultI.StrictCone
end
