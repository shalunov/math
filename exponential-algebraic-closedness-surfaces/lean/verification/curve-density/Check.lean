import EACCurveDensity

open EAC

example : CurveTarget := curve_exponential_points_zariski_dense

example {n : ℕ} (hn : 0 < n) (V E : Set (Point n))
    (closed : ClosedG V) (irreducible : Irred V) (free : Free V) (rotund : Rotund V)
    (dim : AddDim V 1) (closedE : ClosedG E) (proper : E ⊂ V) :
    ∃ x : Fin n → ℂ, (x, fun j => Complex.exp (x j)) ∈ V ∧
      (x, fun j => Complex.exp (x j)) ∉ E :=
  curve_exponential_point_outside_closed hn ⟨closed, irreducible, free, rotund⟩ dim closedE proper

#print axioms EAC.curve_exponential_points_zariski_dense
#print axioms EAC.curve_exponential_point_outside_closed
