module
public import RelativeOriginalSupport14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab

/-- The remaining geometric obligation only: on the actual original slow
    coordinate ring, specialize an additive curve on a principal open over
    every prescribed graph point. The full-support equation, exception and
    integer splitting are supplied, not asserted as part of this obligation. -/
def RelativeSmoothSpecialization : Prop :=
  ∀ (n k : ℕ) (V : Set (Point n)) (A : Rows k n)
    (hV : Surface V), Low V → Maximal V A →
    Hyp (imageClosure V A) → Fold (imageClosure V A) → AddDim (imageClosure V A) 1 →
    AtLeast V (EAC.joint A) (k+1) → ¬ AtLeast V (EAC.joint A) (k+2) →
    ∀ (K : Type) [Field K] [Algebra ℂ K] (q : (Point n → ℂ) →ₐ[ℂ] K) (hq : Generic V q)
      (P : MvPolynomial (Coord n) ℂ), (∃ p ∈ V, eval (coords p) P ≠ 0) →
      ∀ (m : ℕ) (B : Rows n k) (C : Rows m n) (D : Rows n m),
        k+m=n → B*A+D*C=1 → (A*B=1 ∧ A*D=0 ∧ C*B=0 ∧ C*D=1) →
        ∀ F E : LaurentRing (slowField q A) m, Irreducible F → ¬F ∣ E →
        FullQ (supportDirections F) →
        E = aeval (inverseCoordinates q A B D) P →
        (∀ G, relativeEval hq hV.1.1 A C G = 0 ↔ F ∣ G) →
        (∀ Q : MvPolynomial (Coord n) ℂ, F ∣ aeval (inverseCoordinates q A B D) Q ↔
          ∀ p ∈ V, eval (coords p) Q = 0) →
        ∀ M : ℕ, 1 ≤ M → ∀ d : slowRing q A, d ≠ 0 →
        ∀ φ : Localization.Away d →+* slowField q A, Function.Injective φ →
          (∀ b : slowRing q A, φ (algebraMap _ _ b) = algebraMap _ _ b) →
        ∀ F' E' : AddMonoidAlgebra (Localization.Away d) (RowZ m),
          mapRingHom _ φ F' = F → mapRingHom _ φ E' = E →
          ∃ g, Principal (imageClosure V A)
            (fun p => ∀ u, p = graph u → SmoothCurveComparison V A P u (slowRing q A) M d F' E') g

/-- Eliminate all generic-model, dimension, support and slab assumptions
    from the parent gate. Only the specialized additive curve with its
    comparison remains; it is not assumed to exist in the original theorem. -/
theorem relativeComponents_of_smoothSpecialization (geo : RelativeSmoothSpecialization) :
    RelativeComponents := by
  apply relativeComponents_of_curveModels
  intro n k V A R f hV low mx req prin base fold add lo hi
  obtain ⟨P,hP⟩ := as_polynomial prin.1
  refine ⟨P,hP,?_⟩
  obtain ⟨p,hp,hn⟩ := prin.2.1
  have hne : ∃ p ∈ V, eval (coords p) P ≠ 0 := ⟨p,hp,hP _ ▸ hn⟩
  apply with_generic hV.1.2.1
  intro K _ _ _ q hq
  obtain ⟨m,dims,B,C,D,split,blocks,F,E,hF,hE,hPE,ker,eqs,_⟩ :=
    generic_open_model hq hV.1.1 hV.2.1 A mx.1.2.2.2.1 lo hi P hne
  have span := original_full_support hq hV A mx B C D dims split lo hi F hF ((ker F).mpr (dvd_refl F))
  refine ⟨m,slowRing q A,slowField q A,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,F,E,hF,hE,span,?_⟩
  exact geo n k V A hV low mx base fold add lo hi K q hq P hne m B C D dims split blocks F E hF hE span hPE ker eqs

end EAC.ResultI.Count.HP.Path.Relative
end
