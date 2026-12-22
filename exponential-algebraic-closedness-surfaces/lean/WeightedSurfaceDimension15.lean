module
public import WeightedAffineDivisor15
public import StrictAffineDegree14
@[expose] public section
noncomputable section
open Set Polynomial Cardinal Algebra
namespace EAC.ResultI.Weighted15
open Return14
variable {n d:ℕ}

/-- The total function field of the *original* additive surface with the
independent physical time parameter has trdeg ≤ 3. Any affine chart
ring in it obeys exactly the bound used by the height-one center proof. -/
theorem surface_total_dimension (Y:Set (Vec n)) (prime:ClosedPrime Y)
    (upper:¬AtLeast Y id (d+1)) :
    letI : (coordIdeal Y).IsPrime:=coordPrime Y prime
    ∀m (v:Fin m→FractionRing (Polynomial (CoordRing Y))), AlgebraicIndependent ℂ v → m≤d+1 := by
  classical
  letI : (coordIdeal Y).IsPrime:=coordPrime Y prime
  let A:=CoordRing Y
  let P:=Polynomial A
  let F:=FractionRing P
  have fd : trdeg ℂ F=trdeg ℂ P := by
    rw [←trdeg_add_eq ℂ P,trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (S:=F) (nonZeroDivisors P)),add_zero]
  have pd : trdeg ℂ P=trdeg ℂ A+1 := by rw [←trdeg_add_eq ℂ A,Polynomial.trdeg_of_isDomain]
  have ub : trdeg ℂ F≤(d:Cardinal)+1 := fd.trans_le (pd.trans_le (add_le_add_left (coordinate_degree Y prime upper) 1))
  intro m v hv
  have h := hv.cardinalMk_le_trdeg.trans ub
  rw [mk_fin] at h
  exact_mod_cast h

theorem scaled_chart_bound {R:Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (Y:Set (Vec n)) (prime:ClosedPrime Y) (upper:¬AtLeast Y id (d+1)) :
    letI : (coordIdeal Y).IsPrime:=coordPrime Y prime
    ∀f:R→ₐ[ℂ]FractionRing (Polynomial (CoordRing Y)),Function.Injective f →
    ∀m (v:Fin m→FractionRing R),AlgebraicIndependent ℂ v → m≤d+1 := by
  letI : (coordIdeal Y).IsPrime:=coordPrime Y prime
  intro f fi m v hv
  let g:=IsFractionRing.liftAlgHom (K:=FractionRing R) (g:=f) fi
  exact surface_total_dimension Y prime upper m _ (hv.map' g.injective)

end EAC.ResultI.Weighted15
end
