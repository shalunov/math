module
public import StrictFunctionVertical14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)}

/-- A proper polynomial cut on a prime affine surface is contained over
a proper algebraic divisor on *every* dominant two-row base. -/
theorem proper_cut_eliminant (hx : ClosedPrime X) (hi : ¬ AtLeast X id 3)
    (B : Rows 2 n) (dom : Dominant X (addMap B)) (f : Vec n → ℂ) (hf : Poly f)
    (nonzero : ∃ x ∈ X, f x ≠ 0) :
    ∃ D : BasePoly, D ≠ 0 ∧ ∀ x ∈ X, f x = 0 → eval (addMap B x) D = 0 := by
  obtain ⟨p,ir,_,rel⟩ := vertical_function_prime hx hi B dom f hf
  refine ⟨p.coeff 0,?_,?_⟩
  · intro he
    obtain ⟨x,hx,hv⟩ := nonzero
    obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr he
    have unit := (ir.isUnit_or_isUnit hq).resolve_left Polynomial.not_isUnit_X
    let φ : Polynomial BasePoly →+* ℂ :=
      (Polynomial.evalRingHom (f x)).comp (Polynomial.mapRingHom (eval (addMap B x)))
    have h : φ p = 0 := rel x hx
    rw [hq,map_mul] at h
    exact mul_ne_zero (show φ Polynomial.X ≠ 0 by simpa [φ] using hv) (unit.map φ).ne_zero h
  · intro x hx he
    have h := rel x hx
    rw [he,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map] at h
    exact h

/-- A single nonzero base equation protects *all* ambient coordinates from
branching for one dominant two-row map. -/
theorem regular_projection_equations (hx : ClosedPrime X) (hi : ¬ AtLeast X id 3)
    (A : Rows 2 n) (dom : Dominant X (addMap A)) :
    ∃ (p : Fin n → Polynomial BasePoly) (D : BasePoly), D ≠ 0 ∧
     (∀ x ∈ X, ∀ j, ((p j).map (eval (addMap A x))).eval (x j) = 0) ∧
     ∀ y, eval y D ≠ 0 → ∀ j z, ((p j).map (eval y)).eval z = 0 →
       ((p j).map (eval y)).derivative.eval z ≠ 0 := by
  classical
  choose p ir degree rel using coordinate_vertical_prime hx hi A dom
  choose D hn a b bez using fun j => discriminant_denominator (p j) (ir j) (degree j)
  refine ⟨p,∏ j, D j,Finset.prod_ne_zero_iff.mpr (fun j _ => hn j),fun x hx j => rel j x hx,?_⟩
  intro y hy j z hz hd
  let μ := eval y
  have H : ∏ j, μ (D j) ≠ 0 := by simpa only [map_prod] using hy
  have nz := Finset.prod_ne_zero_iff.mp H j (Finset.mem_univ j)
  have e := congrArg (fun Q : Polynomial BasePoly => (Q.map μ).eval z) (bez j)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,← Polynomial.derivative_map] at e
  change _ * ((p j).map μ).eval z + _ * ((p j).map μ).derivative.eval z = μ (D j) at e
  rw [hz,hd] at e
  exact nz (by simpa using e.symm)

end EAC.ResultI.StrictCone
end
