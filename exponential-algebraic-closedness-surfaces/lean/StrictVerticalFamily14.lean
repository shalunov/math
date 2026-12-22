module
public import StrictAffineProjection14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)}

/-- Actual irreducible, positive-degree equation for every coordinate above
the same two-row projection in *arbitrary* ambient dimension. The other
coordinates need not be primitive elements for the function field. -/
theorem coordinate_vertical_prime (hx : ClosedPrime X) (hi : ¬ AtLeast X id 3)
    (A : Rows 2 n) (dom : Dominant X (addMap A)) (j : Fin n) :
    ∃ p : Polynomial BasePoly, Irreducible p ∧ p.natDegree ≠ 0 ∧
      ∀ x ∈ X, (p.map (eval (addMap A x))).eval (x j) = 0 := by
  let F (x : Vec n) : Vec 3 := Fin.cons (x j) (addMap A x)
  let Y := StrictInitial.hull (F '' X)
  have polys (i : Fin 3) : Poly (fun x => F x i) := by
    cases i using Fin.cases with
    | zero => exact Poly.x j
    | succ i => have pol := poly_linear ((LinearMap.proj i).comp (integralRows A))
                simpa [F] using pol
  have prime : ClosedPrime Y := by
    apply StrictInitial.hull_prime (hx.1.image _)
    intro f g pf pg eq
    have h := hx.2.2 _ _ (pf.comp F polys) (pg.comp F polys) (fun x hX => eq _ ⟨x,hX,rfl⟩)
    exact h.imp (fun h _ ⟨x,hx,e⟩ => e ▸ h x hx) (fun h _ ⟨x,hx,e⟩ => e ▸ h x hx)
  have lower : AtLeast Y id 2 := by
    refine ⟨Fin.succEmb 2,fun f hf he => dom f hf (fun x hX => ?_)⟩
    exact he (F x) (StrictInitial.subset_hull _ ⟨x,hX,rfl⟩)
  have upper : ¬ AtLeast Y id 3 := by
    intro h
    have eq := full_initial prime h
    apply additive_coordinate_equation hx hi A j
    intro f pf he y
    exact (show y ∈ Y from eq ▸ mem_univ _) f pf (by rintro _ ⟨x,hX,rfl⟩; exact he x hX)
  obtain ⟨P,pp,he,eq⟩ := prime_equation_three prime lower upper
  let p := finSuccEquiv ℂ 2 P
  have irr : Irreducible p := pp.irreducible.map (finSuccEquiv ℂ 2)
  have rel (x) (hX : x ∈ X) : (p.map (eval (addMap A x))).eval (x j) = 0 :=
    (vertical_value P _ _).trans ((eq (F x)).mpr (StrictInitial.subset_hull _ ⟨x,hX,rfl⟩))
  refine ⟨p,irr,?_,rel⟩
  intro deg
  have val := Polynomial.eq_C_of_natDegree_eq_zero deg
  have zero : p.coeff 0 = 0 := by
    apply MvPolynomial.funext
    intro y
    simpa only [map_zero] using dom _ (poly_eval (p.coeff 0)) (fun x hx => by
      have h := rel x hx
      -- replace p on the map side only; the coefficient itself remains a base polynomial
      have t : (p.map (eval (addMap A x))).eval (x j) = eval (addMap A x) (p.coeff 0) :=
        (congrArg (fun Q : Polynomial BasePoly => (Q.map (eval (addMap A x))).eval (x j)) val).trans (by simp)
      exact t.symm.trans h) y
  exact irr.ne_zero (val.trans (by rw [zero,map_zero]))

/-- There is one imaginary base point avoiding all leading-coefficient and
discriminant divisors in the full ambient coordinate list. Thus all
vertical roots there are simple simultaneously and their degrees persist. -/
theorem simultaneous_simple_fibre (p : Fin n → Polynomial BasePoly) (ir : ∀ j, Irreducible (p j))
    (degree : ∀ j, (p j).natDegree ≠ 0) :
    ∃ v, ∀ j, let f := (p j).map (eval (imaginaryBase v))
      f.natDegree = (p j).natDegree ∧ ∀ z, f.eval z = 0 → f.derivative.eval z ≠ 0 := by
  classical
  choose D hn a b bez using fun j => discriminant_denominator (p j) (ir j) (degree j)
  let disc := ∏ j, (D j * (p j).leadingCoeff)
  have nz : disc ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ =>
    mul_ne_zero (hn j) (Polynomial.leadingCoeff_ne_zero.mpr (ir j).ne_zero))
  obtain ⟨v,good⟩ := imaginary_avoids nz
  let μ := eval (imaginaryBase v)
  have eq (j : Fin n) : μ (D j) * μ (p j).leadingCoeff ≠ 0 := by
    have H : ∏ j, μ (D j*(p j).leadingCoeff) ≠ 0 := by rwa [← map_prod]
    simpa only [map_mul] using (Finset.prod_ne_zero_iff.mp H j (Finset.mem_univ j))
  refine ⟨v,fun j => ⟨Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (right_ne_zero_of_mul (eq j)),?_⟩⟩
  intro z hr hd
  have H := congrArg (fun f : Polynomial BasePoly => (f.map μ).eval z) (bez j)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,← Polynomial.derivative_map] at H
  change _ * ((p j).map μ).eval z + _ * ((p j).map μ).derivative.eval z = μ (D j) at H
  rw [hr,hd] at H
  exact left_ne_zero_of_mul (eq j) (by simpa using H.symm)

end EAC.ResultI.StrictCone
end
