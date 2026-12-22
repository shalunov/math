module
public import WeightedCrossingPair15
public import Mathlib.RingTheory.PowerSeries.Basic
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {σ K:Type} [Finite σ] [CommSemiring K]

/-- Degree-n coefficient after the genuine monomial substitution
X_i = residue_i * t^(w_i); distinct exponents retain distinct residue
monomials even at equal total degree. -/
def symbolAt (w:σ→ℕ) (pos:∀i,w i≠0) (f:MvPowerSeries σ K) (n:ℕ) : MvPolynomial σ K :=
  ∑ m∈(Finsupp.finite_of_nat_weight_eq w pos n).toFinset,
    MvPolynomial.monomial m (MvPowerSeries.coeff m f)

theorem symbol_coeff (w:σ→ℕ) (pos:∀i,w i≠0) (f:MvPowerSeries σ K) (n:ℕ) (m:σ→₀ℕ) :
    (symbolAt w pos f n).coeff m = if Finsupp.weight w m=n then MvPowerSeries.coeff m f else 0 := by
  classical
  simp only [symbolAt,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,Finset.sum_ite_eq',Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

def weightedExpansion (w:σ→ℕ) (pos:∀i,w i≠0) (f:MvPowerSeries σ K) : PowerSeries (MvPolynomial σ K) :=
  PowerSeries.mk (symbolAt w pos f)

theorem expansion_coeff (w:σ→ℕ) (pos:∀i,w i≠0) (f:MvPowerSeries σ K) (n:ℕ) (m:σ→₀ℕ) :
    (PowerSeries.coeff n (weightedExpansion w pos f)).coeff m =
      if Finsupp.weight w m=n then MvPowerSeries.coeff m f else 0 := by
  rw [weightedExpansion,PowerSeries.coeff_mk,symbol_coeff]

theorem expansion_injective (w:σ→ℕ) (pos:∀i,w i≠0) :
    Function.Injective (weightedExpansion (K:=K) w pos) := by
  intro f g eq
  apply MvPowerSeries.ext
  intro m
  have e := congrArg (fun P:PowerSeries (MvPolynomial σ K)=>(PowerSeries.coeff (Finsupp.weight w m) P).coeff m) eq
  simpa [expansion_coeff] using e

theorem expansion_mul (w:σ→ℕ) (pos:∀i,w i≠0) (f g:MvPowerSeries σ K) :
    weightedExpansion w pos (f*g)=weightedExpansion w pos f * weightedExpansion w pos g := by
  classical
  apply PowerSeries.ext
  intro n
  apply MvPolynomial.ext
  intro m
  rw [expansion_coeff,PowerSeries.coeff_mul,MvPolynomial.coeff_sum,MvPowerSeries.coeff_mul]
  simp only [MvPolynomial.coeff_mul,expansion_coeff]
  rw [Finset.sum_comm]
  let W : (σ→₀ℕ) →+ ℕ := Finsupp.weight w
  have pick (t:(σ→₀ℕ) × (σ→₀ℕ)) (ht:t∈Finset.antidiagonal m) :
      (∑ p∈Finset.antidiagonal n,
        (if W t.1=p.1 then MvPowerSeries.coeff t.1 f else 0) *
        (if W t.2=p.2 then MvPowerSeries.coeff t.2 g else 0)) =
      if W m=n then MvPowerSeries.coeff t.1 f*MvPowerSeries.coeff t.2 g else 0 := by
    have weight : W t.1+W t.2=W m := (map_add W t.1 t.2).symm.trans (congrArg W (Finset.mem_antidiagonal.mp ht))
    have term (p:ℕ×ℕ) : (if W t.1=p.1 then MvPowerSeries.coeff t.1 f else 0) *
        (if W t.2=p.2 then MvPowerSeries.coeff t.2 g else 0) =
        if (W t.1,W t.2)=p then MvPowerSeries.coeff t.1 f*MvPowerSeries.coeff t.2 g else 0 := by
      simp only [Prod.mk.injEq,Prod.ext_iff]
      split_ifs <;> simp_all
    simp only [term,Finset.sum_ite_eq,Finset.mem_antidiagonal,weight]
  calc
    _ = ∑ t∈Finset.antidiagonal m, if W m=n then MvPowerSeries.coeff t.1 f*MvPowerSeries.coeff t.2 g else 0 := by by_cases e:W m=n <;> simp [e,W] at *
    _ = _ := Finset.sum_congr rfl fun t ht=>(pick t ht).symm

/-- Ring homomorphism on the *entire* completed local ring, not merely
on polynomials; equality of series is reflected without any genericity
assumption on the coefficients. -/
def crossingSubst (w:σ→ℕ) (pos:∀i,w i≠0) :
    MvPowerSeries σ K →+* PowerSeries (MvPolynomial σ K) where
  toFun := weightedExpansion w pos
  map_mul' := expansion_mul w pos
  map_one' := by
    classical
    apply PowerSeries.ext
    intro n
    apply MvPolynomial.ext
    intro m
    rw [expansion_coeff,PowerSeries.coeff_one,MvPowerSeries.coeff_one]
    by_cases em : m=0 <;> by_cases en : n=0 <;> simp [em,en,eq_comm,MvPolynomial.coeff_one]
  map_zero' := by
    apply PowerSeries.ext; intro n; apply MvPolynomial.ext; intro m
    simp [expansion_coeff]
  map_add' f g := by
    apply PowerSeries.ext; intro n; apply MvPolynomial.ext; intro m
    simp only [expansion_coeff,map_add,MvPolynomial.coeff_add,expansion_coeff]
    split_ifs <;> simp

end EAC.ResultI.Weighted15
end
