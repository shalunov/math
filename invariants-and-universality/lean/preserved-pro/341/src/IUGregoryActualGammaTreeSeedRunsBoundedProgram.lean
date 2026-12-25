import IUGregoryActualGammaPhysicalInputTreeBank
import IUGregoryActualGammaLocalPacketBorel
import IUGregoryActualRawPairRowExtensionality
import IUGregoryActualGammaLiteralAddressGraphInWFPart

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
universe gregoryAddressProgramProofD gregoryAddressProgramProofI

/-- Whole exact graph uniqueness in an extensional raw relation.
Unlike component uniqueness alone, this identifies physically
duplicate Kuratowski rows and rules out an extra record. -/
theorem ModelsIndexGraph.gammaActualGraph_unique
    {D : Type gregoryAddressProgramProofD} {I : Type gregoryAddressProgramProofI}
    {R : D→D→Prop} {idx val : I→D} {a b : D}
    (ha : ModelsIndexGraph R idx val a) (hb : ModelsIndexGraph R idx val b)
    (ext : ∀ x y,(∀ z,R z x↔R z y)→x=y) : a=b := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨i,hxi⟩ := ha.2 x hx
    obtain ⟨y,hy,hyi⟩ := hb.1 i
    exact (hxi.gammaPrefix_same_row ext hyi).symm ▸ hy
  · intro hx
    obtain ⟨i,hxi⟩ := hb.2 x hx
    obtain ⟨y,hy,hyi⟩ := ha.1 i
    exact (hxi.gammaPrefix_same_row ext hyi).symm ▸ hy

/-- Stronger native version of the accepted address assembly:
from the actual tree bank and the fixed command graphs already
in a specified Ω-model, the real literal graph is *formed* in its
well-founded part by the existing bounded program. No completed
address graph, choice of σ's internal value, or global code scan
is assumed. The original raw chart is still the finite-address
physical certificate, not a new WF recursion schema. -/
theorem actual_gammaPacket_literal_graph_formed_from_physical_tree
    {C : RawOmegaRankCode} (hC : C.ExactNativeAxioms)
    {tree fixed pick yes no : ℕ} (F : Set ForbiddenCylinder)
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (physical : RawGammaNumeralInputTree C tree (fun j=>decide (e j∈F)))
    (T : List ℕ→LiteralGammaAddressCommand)
    (literal : ∀ w,Formula.addressDigit w (analyticCommitmentSentence F)=(T w).eval F)
    (f : ModelsGammaNumeralPartialGraph C.R C.nums fixed (gammaFixedArm (gammaLiteralCommandByNumber T)))
    (p : ModelsGammaNumeralPartialGraph C.R C.nums pick (gammaPickArm e onto (gammaLiteralCommandByNumber T)))
    (y : ModelsGammaNumeralPartialGraph C.R C.nums yes (gammaYesArm (gammaLiteralCommandByNumber T)))
    (n : ModelsGammaNumeralPartialGraph C.R C.nums no (gammaNoArm (gammaLiteralCommandByNumber T)))
    (chart : List ℕ→ℕ)
    (localRows : ∀ w,RawGammaNumeralAddressLocalCheck (E:=C.mem) C.nums chart w
      (Formula.addressDigit w (analyticCommitmentSentence F))) :
    ∃ out : WFPart C.R,RawGammaLiteralAddressPacket C.mem C.nums out.val chart
      (fun w=>Formula.addressDigit w (analyticCommitmentSentence F)) := by
  obtain ⟨standard,_ext,pair,sep,union,_order,_up,_cofinal,_coll⟩ := hC
  have hOnly (a : ℕ) (ha : C.R a tree) : ∃ i,a=C.nums i := by
    obtain ⟨i,_,e⟩ := (physical a).mp ha
    exact ⟨i,e.symm⟩
  have read (i : ℕ) : C.R (C.nums i) tree↔e i∈F :=
    (physical.numeral_read standard.nat_injective i).trans decide_eq_true_iff
  have tables : ExactGammaNumeralAddressParameters C.R C.nums e onto
      (gammaLiteralCommandByNumber T) F tree fixed pick yes no := ⟨read,f,p,y,n⟩
  obtain ⟨out,g,_⟩ := standard.actual_analyticCommitment_literal_address_graph_in_WFPart
    hOnly pair union sep e onto T F literal tables
  exact ⟨out,g,localRows⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.ModelsIndexGraph.gammaActualGraph_unique
#print axioms InvariantsUniversality.GregoryFragment.actual_gammaPacket_literal_graph_formed_from_physical_tree
