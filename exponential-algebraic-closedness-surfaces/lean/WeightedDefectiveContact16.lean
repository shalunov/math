module
public import WeightedOriginalMixed16
public import StrictBipolarContact16
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15.BiProjective16
open Pivot15 Pivot15.Ends Block16 StrictInitial
variable {K:Type} [Field K] [Algebra ℂ K] {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_defective_contact (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (IC:InitialComponent V X)(bad:FiberDefect W X):∃h:WeightedContact V,h.onBase:=by
  by_contra no
  obtain ⟨m,B,bs,fd,mini⟩:=choose_saturated hq sf M bad
  obtain ⟨p,inf,hit,lim⟩:=mixed_of_no_contact hq sf st M IC B bs fd mini no
  exact no (mixed_point_contact hq sf st M B bs fd mini inf hit lim)
theorem original_selector_weighted (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (IC:InitialComponent V X):FiberTest W X ∨∃h:WeightedContact V,h.onBase:=
  (fiber_split (initial_split (selector_ranks sf st)) M X IC.1 IC.2.2.2.2.2).imp id (original_defective_contact hq sf st M IC)
end EAC.ResultI.Weighted15.BiProjective16
end
