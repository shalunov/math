module

public import Minkowski50.Sharp

public section

open Matrix Finset MeasureTheory
namespace MinkowskiProduct
open Inhomogeneous

private lemma torus_to_box {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    M A = ∫ x in {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioc 0 1},
      ⨅ z : Fin n → ℤ, ∑ i, (∑ j, A i j * (x j - (z j : ℝ))) ^ 2 := by
  have hq (x : Fin n → ℝ) : Q A (circle x) =
      ⨅ z : Fin n → ℤ, ∑ i, (∑ j, A i j * (x j - (z j : ℝ))) ^ 2 := by
    rw [Q_circle]
    apply le_antisymm
    · apply le_ciInf
      intro z
      exact q_le A x (z:=fun i => (z i : ℝ)) (fun i => ⟨z i,rfl⟩)
    · apply le_q
      intro v hv
      choose z hz using hv
      have he : v = fun i => (z i : ℝ) := funext hz
      rw [he]
      refine ciInf_le ?_ z
      refine ⟨0,?_⟩
      rintro _ ⟨w,rfl⟩
      exact sum_nonneg fun _ _ => sq_nonneg _
  have ht := UnitAddTorus.integral_preimage (Q A) (0 : Fin n → ℝ)
  simp only [Pi.zero_apply,zero_add] at ht
  refine ht.trans ?_
  apply setIntegral_congr_fun
  · simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc
  exact fun x _ => hq x

end MinkowskiProduct

open Matrix Finset MeasureTheory
namespace MinkowskiProduct

/-- The product bound for every lattice shift.

For any nonsingular real matrix A in dimensions one through fifty, one integer
vector brings the product of all coordinate errors down to at most the
covolume divided by two to the power n. -/
theorem product50 (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 50)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0) (c : Fin n → ℝ) :
    ∃ x : Fin n → ℤ, ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  Inhomogeneous.product50 n hn hn' A ha c

/-- All equality cases for Minkowski’s product bound.

No integer vector beats the threshold strictly if and only if a positive
rescaling of the rows and corresponding target coordinates gives an integer
matrix of determinant plus or minus one and half-integer targets. -/
theorem equality50 (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 50)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0) (c : Fin n → ℝ) :
    (∀ x : Fin n → ℤ, |A.det| / 2^n ≤ ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i|) ↔
      ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ |(diagonal d * A).det| = 1 ∧
      (∀ i j, ∃ k : ℤ, d i * A i j = k) ∧ (∀ i, ∃ k : ℤ, d i * c i = (k:ℝ) + 1/2) :=
  Inhomogeneous.equality50 hn hn' ha c

/-- The sharp mean-square distance bound for stable lattices.

Stability is the condition on Gram determinants below: no independent family
of lattice vectors spans a parallelepiped of volume below one. The integral
averages the squared distance from A x to the lattice over a parameter box
of volume one. Equality means an integral unimodular change of basis gives
an orthogonal matrix. -/
theorem stable_sharp50 (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 50)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : |A.det| = 1)
    (hstable : ∀ r : ℕ, 1 ≤ r → r < n → ∀ U : Matrix (Fin n) (Fin r) ℝ,
      (∀ i j, ∃ a : ℤ, U i j = a) →
      let G := (A*U)ᵀ * (A*U)
      G.det ≠ 0 → 1 ≤ G.det) :
    let m := ∫ x in {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioc 0 1},
      ⨅ z : Fin n → ℤ, ∑ i, (∑ j, A i j * (x j - (z j : ℝ))) ^ 2
    m ≤ (n:ℝ) / 12 ∧ (m = (n:ℝ) / 12 ↔
      ∃ U : Matrix (Fin n) (Fin n) ℝ, (∀ i j, ∃ a : ℤ, U i j = a) ∧
        |U.det| = 1 ∧ (A*U)ᵀ * (A*U) = 1) :=
  by
    dsimp only
    rw [← torus_to_box]
    exact Inhomogeneous.stable_sharp50 (A:=A) hn hn' ⟨hdet, hstable⟩

end MinkowskiProduct

#print axioms MinkowskiProduct.product50
#print axioms MinkowskiProduct.equality50
#print axioms MinkowskiProduct.stable_sharp50
