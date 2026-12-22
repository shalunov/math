module
public import WeightedDefectiveContact16
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15
open BiProjective16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
theorem defective_contact (sf:Surface V)(st:Strict V)(M:FiberModel V R W)(IC:InitialComponent V X)(bad:FiberDefect W X):
    ∃h:WeightedContact V,h.onBase:=with_generic sf.1.2.1 (fun _ _ _ _ _ hq=>original_defective_contact hq sf st M IC bad)
theorem surface_selector_cases (sf:Surface V)(st:Strict V)(req:Request V R):
    ∃W,FiberModel V R W ∧∀X,InitialComponent V X→FiberTest W X ∨∃h:WeightedContact V,h.onBase:=by
  obtain ⟨W,model⟩:=fiber_model sf (selector_ranks sf st) req
  exact ⟨W,model,fun X ic=>with_generic sf.1.2.1 (fun _ _ _ _ _ hq=>original_selector_weighted hq sf st model ic)⟩
end EAC.ResultI.Weighted15
end
