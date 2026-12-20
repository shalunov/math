module

public import SKR102GaugeCyclicPairing
public import SKFilmTail

@[expose] public section


noncomputable section
open MeasureTheory Micro
open scoped InnerProductSpace ENNReal
namespace SK
open PhysicalRenewal.Mehl

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Actual two-tag numerator is bounded by the full increased-rate heat
trace as soon as every exact finite invariant prefix is checked. The
trace is evaluated in the literal common spin–occupation basis, not
in auxiliary finite coordinates, and this operator result uses no
path/calendar trace identity. -/
theorem r102_rooted_tagged_numerator_le_of_actual_prefixes
    (b : HilbertBasis ℕ ℝ E) (bTag : HilbertBasis I ℝ E) (U V G R : E→L[ℝ] E)
    (hU : hsMass b U≠⊤) (hV : hsMass b V≠⊤)
    (sU : U.IsSymmetric) (sG : G.IsSymmetric) (sR : R.IsSymmetric)
    {Z' : ℝ}
    (hPrefix : ∀ k : ℕ, (∑ i ∈ Finset.range (2^k),
      ⟪(G ∘L U ∘L R) (b i),(G ∘L V ∘L R) (b i)⟫_ℝ)≤Z') :
    (∑' i,⟪bTag i,V (R (R (U (G (G (bTag i))))))⟫_ℝ)≤Z' := by
  have fg (W : E→L[ℝ] E) (h : hsMass b W≠⊤) : hsMass b (G ∘L W ∘L R)≠⊤ := by
    have hw := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h)
      (hsMass_comp_right b W R)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw)
      (hsMass_comp_left b G (W ∘L R))
  have H := PhysicalRenewal.Mehl.r102_gauge_pairing_le_of_dyadic_prefixes b
    (G ∘L U ∘L R) (G ∘L V ∘L R) (fg U hU) (fg V hV) Z' hPrefix
  rw [PhysicalRenewal.Mehl.r102_gauge_cyclic_pairing b U V G R hU hV sU sG sR] at H
  let P := (R ∘L R) ∘L (U ∘L (G ∘L G))
  have hP : hsMass b P≠⊤ := by
    have h := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU)
      (hsMass_comp_right b U (G ∘L G))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h)
      (hsMass_comp_left b (R ∘L R) (U ∘L (G ∘L G)))
  have hEq := actual_hs_product_trace_basis_irrel b bTag V P hV hP
  change (∑' i,⟪b i,V (P (b i))⟫_ℝ)≤Z' at H
  rw [hEq] at H
  exact H

/-- Composition of the exact rooted tagged trace, finite invariant
Hermitian trace comparison, and true original rate perturbation.
The numerator is the actual chronological product with the squared
half-gauge at the initial mark and the other squared half-gauge at
the first terminal spin. No raw path stationarity is used. -/
theorem r102_film_rooted_bill_of_actual_prefix_traces
    {n : ℕ} {Γ β θ t : ℝ} (μ : Measure (History n)) (v : Cube n)
    (b : HilbertBasis ℕ ℝ E) (bTag : HilbertBasis I ℝ E) (U V G R : E→L[ℝ] E)
    (hU : PhysicalRenewal.Mehl.hsMass b U≠⊤) (hV : PhysicalRenewal.Mehl.hsMass b V≠⊤)
    (sU : U.IsSymmetric) (sG : G.IsSymmetric) (sR : R.IsSymmetric)
    {Z Z' : ℝ} (hZ : 0<Z)
    (hRate : Z'≤Real.exp (β*Γ*n*(Real.cosh θ-1))*Z)
    (hPrefix : ∀ k : ℕ, (∑ i ∈ Finset.range (2^k),
      ⟪(G ∘L U ∘L R) (b i),(G ∘L V ∘L R) (b i)⟫_ℝ)≤Z')
    (hMark : (∫ p, Real.exp (θ*(film v p 0-film v p t)) ∂μ) =
      (∑' i,⟪bTag i,V (R (R (U (G (G (bTag i))))))⟫_ℝ)/Z) :
    (∫ p, Real.exp (θ*(film v p 0-film v p t)) ∂μ)≤tiltBill n Γ β θ := by
  have H := r102_rooted_tagged_numerator_le_of_actual_prefixes b bTag U V G R hU hV sU sG sR hPrefix
  rw [hMark,div_le_iff₀ hZ,tiltBill]
  exact H.trans hRate

end SK
#print axioms SK.r102_film_rooted_bill_of_actual_prefix_traces
