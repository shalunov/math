import IU892MarginalTransfer
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w mu c k a : X}
variable (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w) (hm : Probability mu c w)

include ad hc hm in
theorem diffuse_coin_part (ck : Closed k c w) (pos : ¬ NullBorel mu k c w)
    (atom : NoPointMass mu k c w) (fine : Fine mu k w) : CoinPart Z hw mu k c := by
  obtain ⟨d,_,f,_,_,h⟩ := distribution_exists Z hw hc hm ad ck pos atom
  exact ⟨d,f,h.gd,h.domain,h.positive,h.graph,h.inj,distribution_continuous Z hw hc hm ck h,
    distribution_marginal Z hw hc hm ck atom fine h⟩

include Z hw ad hc hm in
theorem positive_monochromatic (ck : Closed k c w) (pos : ¬ NullBorel mu k c w)
    (atom : NoPointMass mu k c w) (fine : Fine mu k w) (a : X) :
    ∃ t, Closed t c w ∧ Sub t k ∧ (Sub t a ∨ DisjointIn t a) ∧ ¬ NullBorel mu t c w :=
  closed_piece Z hw hc ad hm (diffuse_coin_part Z hw ad hc hm ck pos atom fine) a

/-- Every actual internal subset of the binary tape space belongs to
the completion of each actual internal Borel probability. The map to
binary tapes is used only on a conull part of the positive closed carrier.
The unnormalized bound suffices because the exceptional set has measure zero. -/
theorem arbitrary_completed (Z : ZF X) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hm : Probability mu c w) (ha : Sub a c) :
    Completed mu a c w := by
  by_contra bad
  obtain ⟨k,ck,p,atom,fine,none⟩ := failure_no_coin_part Z hw hc ad hm ha bad
  exact none (diffuse_coin_part Z hw ad hc hm ck p atom fine)

#check positive_monochromatic
#check arbitrary_completed
#print axioms positive_monochromatic
#print axioms arbitrary_completed
end IU892Transfer
