import IUGregoryActualGammaLocalChartDigitsBorel
import IUGregoryBorelActualPairAtomShapes
import Mathlib.Data.Set.Countable

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open scoped Classical

universe gammaLocalPacketX
section
variable {X : Type gammaLocalPacketX} [MeasurableSpace X]

/-- Jointly address a varying numerical coordinate in an actually
coded countable tape; the proof needs no readable choice function. -/
theorem gammaLocal_selectNumeral_measurable
    (nums : X→ℕ→ℕ) (hNum : ∀ n,Measurable (fun z=>nums z n))
    (d : X→ℕ) (hD : Measurable d) :
    Measurable (fun z=>nums z (d z)) := by
  intro U hU
  have eq : (fun z=>nums z (d z)) ⁻¹' U =
      ⋃ n : ℕ,(d ⁻¹' {n}) ∩ ((fun z=>nums z n) ⁻¹' U) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    exact ⟨fun h=>⟨d z,rfl,h⟩,fun ⟨k,hk,h⟩=>hk.symm ▸ h⟩
  rw [eq]
  exact MeasurableSet.iUnion fun n=>((measurableSet_singleton n).preimage hD).inter
    (hU.preimage (hNum n))

/-- The actual exact numerical graph and raw finite-address chart,
on the same visible ambient candidate. The graph's entire
membership is read, not merely some designated input rows.
There is no WF-of-ambient clause. -/
def RawGammaLiteralAddressPacket (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ)
    (graph : ℕ) (chart : List ℕ→ℕ) (d : List ℕ→ℕ) : Prop :=
  ModelsIndexGraph (rawMem E) nums
    (fun k=>nums (d ((Encodable.decode (α:=List ℕ) k).getD []))) graph ∧
    ∀ w,RawGammaNumeralAddressLocalCheck (E:=E) nums chart w (d w)

theorem rawGammaLiteralAddressPacket_borel
    (E : X→ℕ→ℕ→Bool) (hE : ∀ a b,Measurable (fun z=>E z a b))
    (nums : X→ℕ→ℕ) (hNum : ∀ n,Measurable (fun z=>nums z n))
    (graph : X→ℕ) (hGraph : Measurable graph)
    (chart : X→List ℕ→ℕ) (hChart : ∀ w,Measurable (fun z=>chart z w))
    (d : X→List ℕ→ℕ) (hDigit : ∀ w,Measurable (fun z=>d z w)) :
    MeasurableSet {z | RawGammaLiteralAddressPacket (E z) (nums z) (graph z) (chart z) (d z)} := by
  apply RawBorelTest.conjunction
  · exact raw_model_index_graph_borel E hE nums
      (fun z k=>nums z (d z ((Encodable.decode (α:=List ℕ) k).getD []))) graph hNum
      (fun k=>gammaLocal_selectNumeral_measurable nums hNum _ (hDigit _)) hGraph
  · exact rawGammaNumeralAddressChart_borel E hE nums hNum chart hChart d hDigit

end
end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.rawGammaLiteralAddressPacket_borel
