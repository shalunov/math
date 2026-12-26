import SwapArithmetic1634
import NegativeTables1634
import GatesAfter1634

/-! Two different Cohen endings with the same locked rows at the same
cardinals. All occurrences of Q and of the iteration use §16.3.5's
own carriers. No instance of its existence claim is postulated. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV IU1631
universe u

abbrev Last := PosetRO (IU1635.WithReals K2.{u} K3 K1)

/-- Binary and real nonuniversality on the actual order of the
no-iteration ending. The ordinal restrictions allow arbitrary named
labels as well as labels required to be injective. -/
structure LastCase : Prop where
  nontrivial : Nontrivial Last.{u}
  arithmetic : Arithmetic Last.{u}
  higher : Power Last.{u} K2 K3
  powerEq : IU1635.PowerEq (IU1635.WithReals K2.{u} K3 K1) ℵ₀ K2
  powers : IU1635.Powers (IU1635.WithReals K2.{u} K3 K1) K2 K3 K1
  binaryRectangle : Borel.binaryRestriction K2 K1 Last.{u} = ⊥
  ordinaryRectangle : Borel.ordinaryRestriction K2 K1 Last.{u} = ⊥
  ordinarySquare : Borel.ordinaryRestriction K2 K2 Last.{u} = ⊥
  binarySquare : Borel.binaryRestriction K2 K2 Last.{u} = ⊥
  realRectangle : Borel.realBinaryTruth K2 K1 Last.{u} = ⊥
  realSquare : Borel.realBinaryTruth K2 K2 Last.{u} = ⊥
  noAbstract : Borel.abstractTruth K2 Last.{u} = ⊥

theorem lastCase (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (prep : IU1635.Preparation K2.{u} K3 K1)
    (neg : IU1635.Negative K2.{u} K3 K1) : LastCase.{u} := by
  have ha := withRealsArithmetic hCH prep
  obtain ⟨br,orr,os,bs⟩ := Borel.negativeTables neg
  obtain ⟨rr,rs,na⟩ := Borel.negativeReals neg ha.continuum
  exact ⟨withRealsNontrivial,ha,ofPowerEq inf3 neg.2.2.2 (ha.preserved _ inf3),
    toPowerEq ha.continuum,neg.2.2,br,orr,os,bs,rr,rs,na⟩

/-- The Boolean implication is valid even below a proper condition
witnessing an intermediate ordinal square. -/
structure GraphCase (g : IU1635.Gates K3.{u} K1) : Prop where
  signed : g.Signed
  iterationSize : g.Size
  iterationClosed : g.Closed
  iterationCC : g.CC
  powers : IU1635.Powers g.Full K2 K3 K1
  full : GatesFacts g
  universalGraph : IU1635.Universal g.Full K2 g.host
  intermediatePower : Power (PosetRO g.Full) K1 K3
  intermediateHigher : Power (PosetRO g.Full) K2 K3
  ladders : IU1635.Guesses g.Full K2 K1 (IU1635.ladderSet K2 K1)
  nontrivial : Nontrivial (Ending g.Full)
  facts : CohenFacts g.Full
  ascend :
    leftLift (Add K2.{u}) (ordinalSquare K2 (PosetRO g.Full)) ≤
      Borel.abstractTruth K2 (Ending g.Full)

theorem graphCase (h : IU1635.Hyp K2.{u} K3 K1)
    (prep : IU1635.Preparation K2.{u} K3 K1)
    (pos : IU1635.Positive K3.{u} K1) :
    ∃ g : IU1635.Gates K3.{u} K1, GraphCase g := by
  obtain ⟨g,sg,hs,hcl,hcc,hg,hp,hl⟩ := pos
  have hf := gatesFacts prep hs hcl hcc
  have : Nonempty g.Full := hf.ne
  have hc := gatesAfter h prep hs hcl hcc hp
  let t := Classical.arbitrary (g.Full × Add K2.{u})
  have hn : Nontrivial (Ending g.Full) :=
    ⟨⟨condition t,⊥,fun e => roSet_bot t ((condition_le_iff _ _).mp e.le)⟩⟩
  refine ⟨g,sg,hs,hcl,hcc,hp,hf,hg,ofPowerEq inf3 hp.1 (hf.preserved _ inf3),
    ofPowerEq inf3 hp.2 (hf.preserved _ inf3),hl,hn,hc,?_⟩
  rw [← listTruth_eq_ordinalSquare _ inf2]
  exact hc.ascend

theorem lockedReceiver (h : IU1635.Hyp K2.{u} K3 K1)
    (block : IU1635.LockedBlock K2.{u} K3 K1) :
    LastCase.{u} ∧ ∃ g : IU1635.Gates K3.{u} K1, GraphCase g :=
  ⟨lastCase (h.gch _ le_rfl) block.1 block.2.1,graphCase h block.1 block.2.2⟩

end IU1634
end
#print axioms IU1634.lastCase
#print axioms IU1634.graphCase
#print axioms IU1634.lockedReceiver
