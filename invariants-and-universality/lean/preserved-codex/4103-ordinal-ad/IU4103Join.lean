import IU4103Determinacy
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102
universe u
variable {V : Type u} [Membership V V]

theorem simultaneousOfTowerInputs (H : ZF V) {w a L C E Q θ R P : V}
    (hw : omega w) (ad : AD w) (oa : ord a) (ac : emb (el a) (el w))
    (ht : tower w a L C E Q) (mo : rowMono Q a) (geo : PrefixGeometry Q a P)
    (hr : rules R θ)
    (hc : countablyManyNoMaxTargets w Q a R ∨ (emb (el θ) (el w) ∧ wellOrderable R)) :
    simultaneous Q a θ R := by
  obtain ⟨j,hj,m⟩ := simultaneousMinimum H hw oa ac ht mo hr
    (countableTargetsOfEither H hw ad hr hc)
  obtain ⟨K,k,f⟩ := fixedVectorUpperOfGeometry H oa ht hr geo hj
  refine ⟨K,k,?_⟩
  intro U hU
  obtain ⟨u,d,s,l,c,e⟩ := m U hU
  exact ⟨d,c,e,f U hU u d s l⟩

theorem targetOfTowerInputs
    (shared : ZF V → ∀ w a L C E Q : V, omega w → AD w → ord a →
      ¬ void a → emb (el a) (el w) → ladder w a L → tower w a L C E Q →
      rowMono Q a ∧ ∃ P, PrefixGeometry Q a P) : target V := by
  intro H w hw ad a oa pos ac L hl C E Q ht θ R _ hr hc
  obtain ⟨mo,P,geo⟩ := shared H w a L C E Q hw ad oa pos ac hl ht
  exact simultaneousOfTowerInputs H hw ad oa ac ht mo geo hr hc
end IU4103
