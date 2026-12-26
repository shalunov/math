import CohenBounds1634
import CohenSignal1634
import ReadCohen1634
import Endings1634

/-! §16.3.4(b), the Cohen real alternative to the Fσ forcing.
Work directly on the order of the given graph iteration times Cohen.
Choose the decoder independently of the target. A bipartite request in
the graph forcing suffices to identify the appropriate Cohen real name
at every entry. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround IU1631 IU1632 Borel
universe u
variable {g : IU1635.Gates K3.{u} K1}

theorem graphCohenDecoder (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (prep : IU1635.Preparation K2.{u} K3 K1) (hcc : g.CC)
    (hf : GatesFacts g) (hu : IU1635.Universal g.Full K2 g.host) :
    ∃ F : Decoder (Ending g.Full), universal K2 F = ⊤ := by
  have : Nonempty g.Full := hf.ne
  obtain ⟨e⟩ := alphabet hCH
  obtain ⟨enc,d,hd⟩ := packetCode hCH
  obtain ⟨r,hr⟩ := productSeparated g.Full K2
  obtain ⟨v,hv⟩ := productRoster hf.closed inf2 (lowPowers hCH).2.1
  let D := readPacket e d g.host.bit v
  refine ⟨extendSquare r D,top_unique (le_inf (extendSquare_respects r D).ge (le_iInf fun a => ?_))⟩
  choose A hA using fun i j => hv (a i j)
  obtain ⟨b,hb⟩ := cohenBounds prep hcc A
  let u := fun i j => request e (b i) (b j) (A i j)
  have hz := cohenSignal g.host hu u
  have ht := congrArg (leftLift (Add K2)) hz
  rw [leftLift_top,leftLift_iSup] at ht
  refine ht.ge.trans (iSup_le fun f => ?_)
  rw [leftLift_iSup]
  refine iSup_le fun t => ?_
  choose R hR using fun i => packetName hf.closed enc d hd i (b i) (f i)
  choose S hS using fun j => packetName hf.closed enc d hd j (b j) (fun _ => t j)
  refine le_iSup_of_le (fun i => blend (leftIndex (Add K2) (R i)) r)
    (le_iSup_of_le (fun j => blend (leftIndex (Add K2) (S j)) r)
      (le_iInf fun i => le_iInf fun j => ?_))
  refine packetCell e d g.host.bit v r hr (b i) (b j) (A i j) (f i) (t j) (R i) (S j)
    (a i j) (hA i j) (fun x hx => (hR i x hx).2)
    (fun y hy => ⟨(hS j y hy).2.1,(hS j y hy).2.2 0⟩) ?_ _ ((iInf_le _ i).trans (iInf_le _ j))
  intro k l s hi hj
  rcases le_total j i with hji|hij
  · exact (hb i j hji k s (Or.inl hi)).trans (le_max_left _ _)
  · exact (hb j i hij l s (Or.inr hj)).trans (le_max_right _ _)

/-- The same extension has a universal real function and gives every
Borel candidate Boolean value zero. -/
structure MiddleCase (g : IU1635.Gates K3.{u} K1) : Prop extends GraphCase g where
  decoder : ∃ F : Decoder (Ending g.Full), universal K2 F = ⊤
  abstractSquare : abstractTruth K2 (Ending g.Full) = ⊤
  binaryRectangle : ordinaryRestriction K2 K1 (Ending g.Full) = ⊤

theorem middleCase (h : IU1635.Hyp K2.{u} K3 K1)
    (prep : IU1635.Preparation K2.{u} K3 K1) (pos : IU1635.Positive K3.{u} K1) :
    ∃ g : IU1635.Gates K3.{u} K1, MiddleCase g := by
  obtain ⟨g,hg⟩ := graphCase h prep pos
  obtain ⟨F,hF⟩ := graphCohenDecoder (h.gch _ le_rfl) prep hg.iterationCC hg.full hg.universalGraph
  have ha : abstractTruth K2 (Ending g.Full) = ⊤ :=
    top_unique (le_iSup_of_le F hF.ge)
  exact ⟨g,hg,⟨F,hF⟩,ha,top_unique (ha.ge.trans hg.facts.restrict)⟩

end IU1634
end
#print axioms IU1634.graphCohenDecoder
#print axioms IU1634.middleCase
