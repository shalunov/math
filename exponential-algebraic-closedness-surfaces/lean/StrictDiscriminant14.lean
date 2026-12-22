module
public import StrictPrimeEquation14
public import Mathlib.RingTheory.Polynomial.GaussLemma
@[expose] public section
noncomputable section
open Set Polynomial
namespace EAC.ResultI.StrictCone
abbrev BasePoly := MvPolynomial (Fin 2) ℂ

/-- Nonzero polynomials on the two-dimensional base cannot vanish everywhere
on the imaginary real plane. -/
theorem imaginary_avoids {p : BasePoly} (hp : p ≠ 0) :
    ∃ v, MvPolynomial.eval (imaginaryBase v) p ≠ 0 := by
  classical
  by_contra! all
  let f (r : ℝ) := Complex.I * (r : ℂ)
  have inj : Function.Injective f := fun _ _ h =>
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h)
  apply hp
  apply MvPolynomial.funext_set (fun _ => range f) (fun _ => Set.infinite_range_of_injective inj)
  intro x hx
  choose v hv using fun i => hx i trivial
  have e : imaginaryBase v = x := funext hv
  rw [← e,map_zero,all]

theorem clear_polynomial {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (a : Polynomial K) :
    ∃ d : R, d ≠ 0 ∧ ∃ b : Polynomial R,
      b.map (algebraMap R K) = C (algebraMap R K d) * a := by
  obtain ⟨d,hd,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  refine ⟨d,nonZeroDivisors.ne_zero hd,_,he.trans ?_⟩
  rw [← IsScalarTower.algebraMap_smul K,smul_eq_C_mul]

/-- A Bezout identity over the function field gives one single nonzero
discriminant denominator on the original base. -/
theorem discriminant_denominator (p : Polynomial BasePoly) (hp : Irreducible p)
    (hd : p.natDegree ≠ 0) :
    ∃ D : BasePoly, D ≠ 0 ∧ ∃ a b : Polynomial BasePoly,
      a*p + b*p.derivative = C D := by
  classical
  let K := FractionRing BasePoly
  let μ := algebraMap BasePoly K
  have hmu : Function.Injective μ := IsFractionRing.injective _ _
  have hir : Irreducible (p.map μ) :=
    ((hp.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map (K := K)).mp hp
  obtain ⟨a,b,hbez⟩ := hir.separable
  obtain ⟨d,hd',a',ha⟩ := clear_polynomial (R := BasePoly) a
  obtain ⟨e,he,b',hb⟩ := clear_polynomial (R := BasePoly) b
  change a'.map μ = C (μ d) * a at ha
  change b'.map μ = C (μ e) * b at hb
  refine ⟨d*e,mul_ne_zero hd' he,C e * a',C d * b',?_⟩
  apply Polynomial.map_injective μ hmu
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    ha,hb,← derivative_map, map_mul]
  change C (μ e) * (C (μ d) * a) * p.map μ + C (μ d) * (C (μ e) * b) * (p.map μ).derivative = _
  calc
    _ = (C (μ d) * C (μ e)) * (a * p.map μ + b * (p.map μ).derivative) := by ring
    _ = _ := by rw [hbez,mul_one]

/-- At some actual imaginary base point a nonconstant irreducible vertical
polynomial has a simple complex root. No density of smooth fibres or
generic smoothness theorem is being assumed. -/
theorem simple_imaginary_root (p : Polynomial BasePoly) (hp : Irreducible p)
    (hd : p.natDegree ≠ 0) :
    ∃ v t, let q := p.map (MvPolynomial.eval (imaginaryBase v))
           q.eval t = 0 ∧ q.derivative.eval t ≠ 0 := by
  classical
  obtain ⟨D,hD,a,b,hbez⟩ := discriminant_denominator p hp hd
  obtain ⟨v,hv⟩ := imaginary_avoids (mul_ne_zero hD (leadingCoeff_ne_zero.mpr hp.ne_zero))
  let μ := MvPolynomial.eval (imaginaryBase v)
  change μ (D * p.leadingCoeff) ≠ 0 at hv
  rw [map_mul] at hv
  have lc := right_ne_zero_of_mul hv
  let q := p.map μ
  have hn : q.natDegree = p.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ lc
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root q (by
    intro eq
    have := natDegree_eq_of_degree_eq_some eq
    exact hd (hn ▸ this))
  refine ⟨v,t,ht,?_⟩
  intro he
  change q.derivative.eval t = 0 at he
  change q.eval t = 0 at ht
  have HH := congrArg (fun f : Polynomial BasePoly => (f.map μ).eval t) hbez
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,← derivative_map] at HH
  change _ * q.eval t + _ * q.derivative.eval t = μ D at HH
  rw [ht,he] at HH
  apply left_ne_zero_of_mul hv
  simpa using HH.symm

end EAC.ResultI.StrictCone
end
