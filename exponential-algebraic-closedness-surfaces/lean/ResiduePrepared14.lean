module
public import ResidueCoordinates14
public import ResidueComparison14
@[expose] public section
noncomputable section
set_option maxHeartbeats 2400000
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {n k m : ℕ} {K : Type} [Field K] [Algebra ℂ K]

def SlabSurvives {L : Type} [Field L] (M : ℕ) (F E : LaurentRing L m) : Prop :=
  ∀ r : ℕ, 0<r → ∀ H : RowZ m →+ RowZ r, FullQ (LinearMap.range H.toIntLinearMap) →
    (∀ a : RowZ m, H a=0 → (∀ i,|a i|≤(M:ℤ)) → a=0) →
    ∀ c : Multiplicative (RowZ m) →* Lˣ, ∃ G : LaurentRing L r, Irreducible G ∧
      G ∣ coset H c F ∧ ¬G ∣ coset H c E ∧ (2≤r → ∀ a t, ¬Associated G (single a 1-single 0 t))

/-- Select the comparison certificate once, at the generic field, BEFORE
choosing the special place. The terminal user supplies only lifted input
coefficients, the graph values, short-character survival and the uniform slab. -/
theorem prepare_raw_comparison {V : Set (Point n)} (hc : ClosedG V)
    (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (B : Rows n k) (C : Rows m n) (D₀ : Rows n m)
    (ablock : A*B=1) (block : B*A+D₀*C=1)
    (P : MvPolynomial (Coord n) ℂ) (F E : LaurentRing (slowField q A) m)
    (eqs : ∀ Q : MvPolynomial (Coord n) ℂ, (∀ p∈V,eval (coords p) Q=0) → F ∣ aeval (inverseCoordinates q A B D₀) Q)
    (e : E=aeval (inverseCoordinates q A B D₀) P) :
    ∃ Z : Finset (slowField q A), ∀ T : Subalgebra ℂ (slowField q A), (∀ a∈Z,a∈T) →
    ∀ (F₀ E₀ : LaurentOver T m), mapAlgHom _ T.val F₀ = F → mapAlgHom _ T.val E₀ = E →
    ∀ (t : Fin n ⊕ Fin k → T), (∀i,T.val (t i)=slowValue q A i) → (∀j,IsUnit (t (.inr j))) →
    ∀ (L : Type) [Field L] [Algebra ℂ L] (Θ : T →ₐ[ℂ] L) (u : Vec k) (M : ℕ), 0<m → 1≤M →
    (∀j,Θ (t (.inr j)) = algebraMap ℂ L (Complex.exp (u j))) →
    fieldMap A (fun j => Θ (t (.inl j))) = (fun i => algebraMap ℂ L (u i)) →
    ShortNonconstant C (fun j => Θ (t (.inl j))) M → Algebra.trdeg ℂ L ≤ 1 →
    SlabSurvives M (mapAlgHom _ Θ F₀) (mapAlgHom _ Θ E₀) →
    SplitSurvivor V A (fun v => eval v P) u := by
  obtain ⟨Z,hZ⟩ := finite_specialized_comparisons F E _ P eqs e
  refine ⟨Z,?_⟩
  intro T hT F₀ E₀ hF hE t ht unit L _ _ Θ u M hm hM phasee az surv curve slab
  obtain ⟨eqs₀,e₀⟩ := hZ T hT F₀ E₀ (inverseResidueLift B D₀ t unit) hF hE
    (inverseResidueLift_val q A B D₀ T t unit ht) L Θ
  have changeCoords := funext (inverseResidueLift_place B D₀ t unit Θ u phasee)
  rw [changeCoords] at eqs₀ e₀
  exact split_of_raw_residue hc A B C D₀ ablock block hm hM u _ az surv curve P _ _ eqs₀ (e₀ ▸ dvd_refl _) slab
end EAC.ResultI.Count.HP.Path.Relative
end
