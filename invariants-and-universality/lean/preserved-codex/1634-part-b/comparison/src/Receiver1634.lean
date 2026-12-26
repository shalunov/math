import BeforeReals1634
import AllReals1634

/-! §16.3.4. The two comparison extensions use the same cardinals
and the same preparation. The locked block is an explicit argument
of the receiver. The separate §16.3.6 positive model is not asserted
here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV IU1631 Borel
universe u

/-- No choice of representatives of the reals is implicit in this
formulation. Both axes of the guest and of its decoder range over all
Cantor reals of the extension. -/
theorem allRealsEquiv {B : Type u} [CompleteBooleanAlgebra B] [Nontrivial B]
    (hp : Power B ℵ₀ K2) (F : Decoder B) : universal K2 F = realUniversal F := by
  obtain ⟨f,hf⟩ := hp.witness
  obtain ⟨e⟩ := natAxis.{u}
  exact indexed_eq_real inf2 hp (fun i n => f i (e ⟨n⟩))
    (fun i j h => (eqBits e (f i) (f j)).trans (hf i j h)) F

def allBorel (B : Type u) [CompleteBooleanAlgebra B] : B :=
  ⨆ F : Decoder B, (⨅ n, bitTest (fun x y => F x y n)) ⊓ realUniversal F

theorem realMiddle {g : IU1635.Gates K3.{u} K1} (hm : MiddleCase g) :
    (∃ F : Decoder (Ending g.Full), realUniversal F = ⊤) ∧ allBorel (Ending g.Full) = ⊥ := by
  have : Nontrivial (Ending g.Full) := hm.nontrivial
  have he := allRealsEquiv hm.facts.arithmetic.continuum
  obtain ⟨F,hF⟩ := hm.decoder
  refine ⟨⟨F,(he F).symm.trans hF⟩,?_⟩
  unfold allBorel
  simp only [← he]
  exact hm.facts.noBorel

theorem realLast (hn : LastCase.{u}) :
    (⨆ F : Decoder Last.{u}, realUniversal F) = ⊥ := by
  have : Nontrivial Last.{u} := hn.nontrivial
  simp only [← allRealsEquiv hn.arithmetic.continuum]
  exact hn.noAbstract

/-- The conclusions obtained from the low-cardinal locked block,
including tests on all real inputs. -/
structure Receiver : Prop where
  m3 : PartA.{u}
  initial : BeforeReals.{u}
  graph : ∃ g : IU1635.Gates K3.{u} K1, MiddleCase g ∧
    Power (PosetRO g.Full) ℵ₀ K1 ∧ countablePowerTruth (PosetRO g.Full) K2 K2 = ⊤ ∧
    (∃ F : Decoder (Ending g.Full), realUniversal F = ⊤) ∧ allBorel (Ending g.Full) = ⊥
  plain : LastCase.{u}
  noOrdinal : ordinalSquare K2 Last.{u} = ⊥
  noList : (faces 1 K2).listTruth Last.{u} K2 (1 : Cardinal.{u}).ord = ⊥
  noRealDecoder : (⨆ F : Decoder Last.{u}, realUniversal F) = ⊥

theorem receiver (hGCH : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (block : IU1635.LockedBlock K2.{u} K3 K1) : Receiver.{u} := by
  have h := cohenComparisons (lowHyp hGCH) block
  obtain ⟨g,hg,hp,hw⟩ := h.afterGraph
  exact ⟨lmsw56_a hGCH,h.initial,⟨g,hg,hp,hw,realMiddle hg⟩,h.withoutGraph,h.noOrdinal,h.noList,
    realLast h.withoutGraph⟩

end IU1634
end
#print axioms IU1634.realMiddle
#print axioms IU1634.realLast
#print axioms IU1634.receiver
