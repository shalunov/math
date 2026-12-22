module
public import ECCountOrdinaryWindows16
public import WeightedOriginalSelector16
public import StrictInitialMove14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone.OrdLift16
variable {n:ℕ}{V:Set (Point n)}{R:Point n→Prop}

/-- The two original strict routes: a physical window already on the specified
principal request, or a true two-scale weighted contact on the additive base. -/
theorem original_strict_cases (sf:Surface V)(st:Strict V)(req:Request V R)
    {f:(Coord n→ℂ)→ℂ}(hp:Principal V R f):
    Nonempty (Window V R) ∨ ∃h:WeightedContact V,h.onBase:=by
  obtain ⟨W,M,ordinary⟩:=actual_ordinary_windows sf st req hp
  obtain ⟨X,ic⟩:=StrictInitial.initial_exists sf st
  rcases with_generic sf.1.2.1 (fun _ _ _ _ _ hq=>
    Weighted15.BiProjective16.original_selector_weighted hq sf st M ic) with ft|hc
  · exact .inl (ordinary X ic ft)
  · exact .inr hc
end EAC.ResultI.StrictCone.OrdLift16
end
