import IntermediatePower1634
import OrdinalNegative1634
import GraphCohen1634

/-! The two intermediate stages and the two Cohen endings from a
single low-cardinal instance of §16.3.5. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV IU1631 Borel
universe u

abbrev Initial := PosetRO (IU1635.Q K2.{u} K3 K1)

structure BeforeReals : Prop where
  nontrivial : Nontrivial Initial.{u}
  preparation : IU1635.Preparation K2.{u} K3 K1
  ch : Power Initial.{u} ℵ₀ K1
  countable : countablePowerTruth Initial.{u} K2 K2 = ⊤
  subsets : Power Initial.{u} K1 K3
  higher : Power Initial.{u} K2 K3
  ordinaryRectangle : ordinaryRestriction K2 K1 Initial.{u} = ⊥
  binaryRectangle : binaryRestriction K2 K1 Initial.{u} = ⊥
  ordinarySquare : ordinaryRestriction K2 K2 Initial.{u} = ⊥
  binarySquare : binaryRestriction K2 K2 Initial.{u} = ⊥
  noOrdinal : ordinalSquare K2 Initial.{u} = ⊥
  noList : (faces 1 K2).listTruth Initial.{u} K2 (1 : Cardinal.{u}).ord = ⊥

theorem beforeReals (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (prep : IU1635.Preparation K2.{u} K3 K1)
    (neg : IU1635.Negative K2.{u} K3 K1) : BeforeReals.{u} := by
  let p := Classical.arbitrary (IU1635.Q K2.{u} K3 K1)
  have hn : Nontrivial Initial.{u} :=
    ⟨⟨condition p,⊥,fun e => roSet_bot p ((condition_le_iff _ _).mp e.le)⟩⟩
  obtain ⟨h0,hω⟩ := preparationIntermediatePower hCH prep
  have hp := prep.2.2.2.2.1
  have hk := prep.2.2.2.1.1 _ inf3
  have hr := tables_no_ordinary inf2 (lt_succ K2) neg.1
  have hs := bot_unique ((square_to_ordinary Initial.{u} (le_succ K1)).trans_eq hr)
  obtain ⟨ho,hl⟩ := (negativeOrdinals neg).1
  exact ⟨hn,prep,h0,hω,ofPowerEq inf3 hp.1 hk,ofPowerEq inf3 hp.2 hk,
    hr,(restriction_eq Initial.{u} inf2 (le_succ K1)).symm.trans hr,
    hs,(restriction_eq Initial.{u} inf2 le_rfl).symm.trans hs,ho,hl⟩

structure CohenComparisons : Prop where
  initial : BeforeReals.{u}
  afterGraph : ∃ g : IU1635.Gates K3.{u} K1, MiddleCase g ∧
    Power (PosetRO g.Full) ℵ₀ K1 ∧ countablePowerTruth (PosetRO g.Full) K2 K2 = ⊤
  withoutGraph : LastCase.{u}
  noOrdinal : ordinalSquare K2 Last.{u} = ⊥
  noList : (faces 1 K2).listTruth Last.{u} K2 (1 : Cardinal.{u}).ord = ⊥

theorem cohenComparisons (h : IU1635.Hyp K2.{u} K3 K1)
    (block : IU1635.LockedBlock K2.{u} K3 K1) : CohenComparisons.{u} := by
  obtain ⟨prep,neg,pos⟩ := block
  have hCH := h.gch ℵ₀ le_rfl
  obtain ⟨g,hg⟩ := middleCase h prep pos
  obtain ⟨ho,hl⟩ := (negativeOrdinals neg).2
  exact ⟨beforeReals hCH prep neg,⟨g,hg,gatesIntermediatePower hCH prep
    hg.iterationClosed hg.iterationCC⟩,lastCase hCH prep neg,ho,hl⟩

end IU1634
end
#print axioms IU1634.beforeReals
#print axioms IU1634.cohenComparisons
