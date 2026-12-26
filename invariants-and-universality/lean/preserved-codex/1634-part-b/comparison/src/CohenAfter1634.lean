import Comparison1634
import OwnerPower1634
import ProductAbstract1634
import PreservedBorel1634

/-! Low cardinals, before and after adding exactly ℵ₂ Cohen reals.
The inequalities are local. Neither endpoint assumes that the
intermediate ordinal square exists or that a binary square fails. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV IU1631
universe u

theorem lowHyp (hGCH : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    IU1635.Hyp K2.{u} K3 K1 :=
  ⟨hGCH, isRegular_succ le_rfl, rfl, lt_succ _,
    SparseSpectrum.successor_power_of_gch inf2 (hGCH K2 inf2) le_rfl (aleph0_pos.trans_le inf2).ne'⟩

abbrev Ending (P : Type u) [Preorder P] := PosetRO (P × Add K2.{u})

structure CohenFacts (P : Type u) [Preorder P] : Prop where
  arithmetic : Arithmetic (Ending P)
  higher : Power (Ending P) K2 K3
  powerEq : IU1635.PowerEq (P × Add K2.{u}) ℵ₀ K2
  powers : IU1635.Powers (P × Add K2.{u}) K2 K3 K1
  binaryBorel : Borel.binaryBorelTruth K2 (Ending P) = ⊥
  noBorel : Borel.borelTruth K2 (Ending P) = ⊥
  ascend :
    leftLift (Add K2.{u}) ((faces 1 K2).listTruth (PosetRO P) K2 (1 : Cardinal.{u}).ord) ≤
      Borel.abstractTruth K2 (Ending P)
  restrict :
    Borel.abstractTruth K2 (Ending P) ≤ Borel.ordinaryRestriction K2 K1 (Ending P)

theorem afterPreparation {P : Type u} [Preorder P] [Nonempty P]
    (h : IU1635.Hyp K2.{u} K3 K1)
    (closed : SparseSpectrum.ClosedBelow K1 P)
    (card : ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → (cardinalCollapseTruth μ : PosetRO P) = ⊥)
    (cc : DeltaCount.ChainCondition K3 (@SparseNames.Compatible P _))
    (size : #P ≤ K3)
    (pow : IU1635.PowerEq P K1 K3) :
    CohenFacts P := by
  have dens : ∃ D : Set P, #D ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ D) :=
    ⟨Set.univ, mk_univ.trans_le size, fun p => ⟨p,le_rfl, Set.mem_univ _⟩⟩
  obtain ⟨f,hf⟩ := ownerWitness pow
  have ch := h.gch ℵ₀ le_rfl
  obtain ⟨hcard,h0,h1,h2⟩ := productArithmeticPreserved ch (h.gch K2 inf2) closed card cc dens f hf
  let t := Classical.arbitrary (P × Add K2.{u})
  have ht : condition t ≠ ⊥ := fun e => roSet_bot t ((condition_le_iff _ _).mp e.le)
  have : Nontrivial (Ending P) := ⟨⟨condition t,⊥,ht⟩⟩
  exact ⟨⟨hcard,h0,h1⟩,h2,toPowerEq h0,⟨toPowerEq h1,toPowerEq h2⟩,
    Borel.noPreservedProductBinaryBorel K2 (lt_succ _) closed (card _ inf2),
    Borel.noPreservedProductBorel K2 (lt_succ _) closed (card _ inf2),
    Borel.product_abstract closed inf2 (lowPowers ch).2.1,(lowRestriction h0).1⟩

end IU1634
#print axioms IU1634.afterPreparation
