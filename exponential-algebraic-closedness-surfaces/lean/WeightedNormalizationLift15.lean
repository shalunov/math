module
public import WeightedLaurentBranch15
public import Mathlib.RingTheory.HahnSeries.Valuation
@[expose] public section
noncomputable section
open Polynomial HahnSeries
namespace EAC.ResultI.Weighted15
variable {A B L:Type} [CommRing A] [CommRing B] [Field L]

/-- A monic equation over elements regular on the Laurent branch cannot
introduce a pole. This holds for the entire normalization, not only the
chosen scaled coordinates. -/
theorem valuation_integral_bound {Γ:Type} [LinearOrderedCommGroupWithZero Γ]
    (v:Valuation L Γ) (f:A→+*L) (bounded:∀a,v (f a)≤1) {x:L}
    (int:f.IsIntegralElem x) : v x≤1 := by
  obtain ⟨p,mon,root⟩:=int
  by_cases hn:p.natDegree=0
  · have e:=Polynomial.eq_one_of_monic_natDegree_zero mon hn
    simp [e] at root
  simp only [Polynomial.eval₂_eq_sum_range,Finset.sum_range_succ,mon.coeff_natDegree,map_one,
    one_mul,add_eq_zero_iff_eq_neg] at root
  apply_fun v at root
  try simp only [Valuation.map_neg,map_pow] at root
  contrapose! root
  refine ne_of_lt (v.map_sum_lt ?_ ?_)
  · simp [hn,(root.trans' zero_lt_one).ne']
  · simp only [Finset.mem_range,map_mul,map_pow]
    intro j hj
    exact mul_lt_of_le_one_of_lt (bounded _) (pow_lt_pow_right₀ root hj)

theorem integral_lift_regular (ι:A→+*B) (φ:B→+*HahnSeries ℤ L)
    (int:ι.IsIntegral) (bounded:∀a,0≤(φ (ι a)).orderTop) :
    ∀b,0≤(φ b).orderTop := by
  intro b
  let v := AddValuation.toValuation (HahnSeries.addVal ℤ L)
  exact valuation_integral_bound v (φ.comp ι) bounded ((int b).map φ)

end EAC.ResultI.Weighted15
end
