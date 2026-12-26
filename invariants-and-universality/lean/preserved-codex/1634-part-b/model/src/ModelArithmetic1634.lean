import Receiver1634
import RealizedPower1634
import IU1636Numerals

/-! Express the two notations for each of the three cardinals in
the same universe as the model provider. Transfer the comparisons
to any witness of the provider's positive graph clause. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV IU1631 Borel

theorem k1_eq : K1.{0} = ℵ_ 1 := succ_aleph0

theorem k2_eq : K2.{0} = ℵ_ 2 := by
  rw [K2,k1_eq,succ_aleph,one_add_one_eq_two]

theorem k3_eq : K3.{0} = ℵ_ 3 := by
  rw [K3,k2_eq,succ_aleph]
  exact congrArg Cardinal.aleph (show (2 : Ordinal.{0}) + 1 = 3 from (Nat.cast_succ 2).symm)

/-- At the graph chosen by the positive-model provider, replacing the
last forcing by Cohen forcing gives this alternative. The two given
powers are the ones *before* adding Cohen reals. -/
theorem sameGraphAlternative
    (hGCH : ∀ a : Cardinal.{0}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (prep : IU1635.Preparation K2.{0} K3 K1) :
    ∀ g : IU1635.Gates (ℵ_ 3 : Cardinal.{0}) (ℵ_ 1), g.Size → g.Closed → g.CC →
      IU1635.Universal g.Full (succ (ℵ_ 1)) g.host →
      IU1635.Powers g.Full (succ (ℵ_ 1)) (ℵ_ 3) (ℵ_ 1) →
      CohenFacts g.Full ∧ Nontrivial (Ending g.Full) ∧
      (∃ F : Decoder (Ending g.Full), realUniversal F = ⊤) ∧ allBorel (Ending g.Full) = ⊥ := by
  rw [← k3_eq,← k1_eq]
  intro g hs hcl hcc hu hp
  have hf := gatesFacts prep hs hcl hcc
  have : Nonempty g.Full := hf.ne
  let p := Classical.arbitrary (g.Full × Add K2.{0})
  have hn : Nontrivial (Ending g.Full) :=
    ⟨⟨condition p,⊥,fun e => roSet_bot p ((condition_le_iff _ _).mp e.le)⟩⟩
  have hc := gatesAfter (lowHyp hGCH) prep hs hcl hcc hp
  obtain ⟨F,hF⟩ := graphCohenDecoder (hGCH _ le_rfl) prep hcc hf hu
  have he := allRealsEquiv hc.arithmetic.continuum
  refine ⟨hc,hn,⟨F,(he F).symm.trans hF⟩,?_⟩
  unfold allBorel
  simp only [← he]
  exact hc.noBorel

/-- The same decoder can be tested on all pairs of Cantor reals
using the provider's ℵ₂ index, with no extra ground size assumption. -/
theorem allRealsAlephTwo {B : Type} [CompleteBooleanAlgebra B] [Nontrivial B]
    (hp : Power B ℵ₀ (ℵ_ 2)) (F : Decoder B) :
    universal (ℵ_ 2) F = realUniversal F := by
  rw [← k2_eq] at hp ⊢
  exact allRealsEquiv hp F

end IU1634
end
#print axioms IU1634.sameGraphAlternative
#print axioms IU1634.allRealsAlephTwo
