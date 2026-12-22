module
public import WeightedFormalSubstitution15
@[expose] public section
noncomputable section
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {σ K:Type} [Finite σ] [CommSemiring K]

/-- Embed the completed local ring *and the additional independent
polynomial variable*, sending that variable to the very same physical t. -/
def totalSubst (w:σ→ℕ) (pos:∀i,w i≠0) :
    Polynomial (MvPowerSeries σ K) →+* PowerSeries (MvPolynomial σ K) :=
  Polynomial.eval₂RingHom (crossingSubst w pos) PowerSeries.X

theorem total_monomial (w:σ→ℕ) (pos:∀i,w i≠0) (a:MvPowerSeries σ K) (j:ℕ) :
    totalSubst w pos (Polynomial.monomial j a) = weightedExpansion w pos a * PowerSeries.X^j :=
  Polynomial.eval₂_monomial _ _

/-- Recover each bidegree of the original (polynomial degree, local exponent)
from the t-degree and the residual monomial. -/
theorem total_recovers (w:σ→ℕ) (pos:∀i,w i≠0)
    (P:Polynomial (MvPowerSeries σ K)) (j:ℕ) (m:σ→₀ℕ) :
    (PowerSeries.coeff (j+Finsupp.weight w m) (totalSubst w pos P)).coeff m =
      MvPowerSeries.coeff m (P.coeff j) := by
  classical
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hp,hq]
  | monomial b a =>
    let N : ℕ := Finsupp.weight w m
    change (PowerSeries.coeff (j+N) (totalSubst w pos (Polynomial.monomial b a))).coeff m=_
    rw [total_monomial,PowerSeries.coeff_mul_X_pow',Polynomial.coeff_monomial]
    by_cases e : b=j
    · subst b
      simp [N,expansion_coeff]
    · by_cases h:b≤j+N
      · rw [if_pos h,expansion_coeff,if_neg e,map_zero]
        have no : Finsupp.weight w m≠j+N-b := by change N≠j+N-b; omega
        simp [no]
      · simp [h,e]

theorem total_injective (w:σ→ℕ) (pos:∀i,w i≠0) :
    Function.Injective (totalSubst (K:=K) w pos) := by
  intro P Q eq
  apply Polynomial.ext
  intro j
  apply MvPowerSeries.ext
  intro m
  have e := congrArg (fun s:PowerSeries (MvPolynomial σ K) =>
      (PowerSeries.coeff (j+Finsupp.weight w m) s).coeff m) eq
  simpa only [total_recovers] using e

theorem total_X (w:σ→ℕ) (pos:∀i,w i≠0) :
    totalSubst (K:=K) w pos Polynomial.X = PowerSeries.X :=
  Polynomial.eval₂_X _ _

theorem total_C (w:σ→ℕ) (pos:∀i,w i≠0) (a:MvPowerSeries σ K) :
    totalSubst w pos (Polynomial.C a)=weightedExpansion w pos a :=
  Polynomial.eval₂_C _ _

theorem expansion_monomial (w:σ→ℕ) (pos:∀i,w i≠0) (m:σ→₀ℕ) (a:K) :
    weightedExpansion w pos (MvPowerSeries.monomial m a) =
    PowerSeries.monomial (Finsupp.weight w m) (MvPolynomial.monomial m a) := by
  classical
  apply PowerSeries.ext; intro d; apply MvPolynomial.ext; intro e
  rw [expansion_coeff,PowerSeries.coeff_monomial,MvPowerSeries.coeff_monomial]
  by_cases he : e=m <;> by_cases hd : d=Finsupp.weight w m <;>
    simp_all [MvPolynomial.coeff_monomial,eq_comm]

end EAC.ResultI.Weighted15
end
