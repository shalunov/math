import IU892DPositiveClosed
import IU892DGap
import IU892DLowerUnion
import IU892DEnvelopeExtrema

/-! If a subset fails completed measurability, a positive closed
carrier admits no positive closed piece on either side of the subset.
The probability, sample space and omega are unchanged throughout. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


theorem failure_carrier (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : Sub a c) (bad : ¬ Completed mu a c w) :
    ∃ k, Closed k c w ∧ ¬ NullBorel mu k c w ∧
      ∀ v, Closed v c w → Sub v k → (Sub v a ∨ DisjointIn v a) → NullBorel mu v c w := by
  obtain ⟨d,hd⟩ := Z.diff c a
  have hd' : Sub d c := fun y h => ((hd y).mp h).1
  obtain ⟨l,_,f,_,hf,_,hF,_,hfu,_,hl,_,hla,_,hmax,_⟩ := coded_envelopes Z hw ad hc ha hm
  obtain ⟨r,_,g,_,hg,_,hH,_,hgu,_,hr,_,hrd,_,hrmax,_⟩ := coded_envelopes Z hw ad hc hd' hm
  obtain ⟨e,he⟩ := Z.diff c l
  obtain ⟨t,ht⟩ := Z.diff e r
  have hpos : ¬ NullBorel mu t c w := by
    intro hn
    obtain ⟨b,hb⟩ := Z.diff c r
    have hab : Sub a b := fun x hx => (hb x).mpr ⟨ha x hx,
      fun h => ((hd x).mp (hrd _ h)).2 hx⟩
    have htl : DiffSet t b l := by
      intro x
      rw [ht x,he x,hb x]
      exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    have same := matching_of_null_gap Z hw hm hl (hr.diff hb) (BM.sub_trans hla hab) htl hn
    exact bad (completed_of_matching_borels Z hw hm hl (hr.diff hb) hla hab same).1
  obtain ⟨G,hG,hopen,hmeet⟩ := open_gap Z hw hf hg hfu hgu
    (fun _ _ h => (hF _ _ h).1) (fun _ _ h => (hH _ _ h).1) he ht
  obtain ⟨k,hk,hkt,hkn⟩ := positive_closed_inside Z hw hc hm hG hopen hmeet hpos
  refine ⟨k,hk,hkn,?_⟩
  intro v hv hvk hmono
  rcases hmono with hva | hva
  · exact increment_null Z hw hc hm hf hfu hF hmax hv hva (fun x hxl hxv =>
      ((he x).mp ((ht x).mp (hkt x (hvk x hxv))).1).2 hxl)
  · have hvd : Sub v d := fun x hx => (hd x).mpr ⟨hv.1 _ hx,hva x hx⟩
    exact increment_null Z hw hc hm hg hgu hH hrmax hv hvd (fun x hxr hxv =>
      ((ht x).mp (hkt x (hvk x hxv))).2 hxr)

#check failure_carrier
#print axioms failure_carrier
end DMeasure
end IU.SmallTests
