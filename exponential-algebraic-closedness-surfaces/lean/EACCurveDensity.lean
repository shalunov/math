module
public import CurveDensityFromExistence
public import EACSurfaceExistence16

@[expose] public section
namespace EAC

/-- Theorem 1(ii), additive dimension one, in every positive ambient dimension.
The polynomial defining a principal open may depend on both halves of the pair. -/
theorem curve_exponential_points_zariski_dense : CurveTarget :=
  CurveLift.density_of_existence surface_exponential_algebraic_closedness

/-- An exponential pair avoids any prescribed proper closed algebraic subset. -/
theorem curve_exponential_point_outside_closed {n : ℕ} (hn : 0 < n) {V E : Set (Point n)}
    (hV : Hyp V) (hd : AddDim V 1) (hE : ClosedG E) (proper : E ⊂ V) :
    ∃ x : Vec n, graph x ∈ V ∧ graph x ∉ E :=
  CurveLift.outside_closed (curve_exponential_points_zariski_dense n hn V hV hd) hV.1 hE proper

#print axioms curve_exponential_points_zariski_dense
#print axioms curve_exponential_point_outside_closed

end EAC
end
