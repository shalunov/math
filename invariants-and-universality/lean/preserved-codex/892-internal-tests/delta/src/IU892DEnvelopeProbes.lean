import IU892MCategory
import IU892DEnvelopeCodes

/-! One closed lower witness and one open upper witness per rational
test. Failed tests use the empty and the full set, respectively. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
open Paste
variable {w c A mu W J i d k : M}

theorem full_open (hw : Omega w) (hc : CantorSpace c w) : OpenIn c c w := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨b,hb,_⟩ := hc
  exact ⟨fun _ h => h,fun _ _ => ⟨z,⟨b,z,hb,hzw,hz.map b⟩,fun t ht => (hz t ht).elim,
    fun _ h _ => h⟩⟩

def InnerProbe (J A mu c w k a : M) : Prop :=
  ∃ i d, PairAt J k i d ∧ Sub a A ∧
    ∀ b, Closed b c w → Sub b A → PositiveAt mu b i d → PositiveAt mu a i d

def OuterProbe (J A mu c w k a : M) : Prop :=
  ∃ i d, PairAt J k i d ∧ Sub A a ∧
    ∀ b, OpenIn b c w → Sub A b → PositiveAt mu a i d → PositiveAt mu b i d

theorem innerProbeD {α : Type*} (J A mu c w k a : α) :
    D fun e : α → M => InnerProbe (e J) (e A) (e mu) (e c) (e w) (e k) (e a) := by
  unfold InnerProbe
  apply D.ex; apply D.ex; apply D.conj; apply dPairAt; apply D.conj; apply D.sub
  apply D.all; apply D.imp; apply closedD; apply D.imp; apply D.sub
  apply D.imp; apply D.PositiveAt; apply D.PositiveAt

theorem outerProbeD {α : Type*} (J A mu c w k a : α) :
    D fun e : α → M => OuterProbe (e J) (e A) (e mu) (e c) (e w) (e k) (e a) := by
  unfold OuterProbe
  apply D.ex; apply D.ex; apply D.conj; apply dPairAt; apply D.conj; apply D.sub
  apply D.all; apply D.imp; apply D.OpenIn; apply D.imp; apply D.sub
  apply D.imp; apply D.PositiveAt; apply D.PositiveAt

theorem inner_probe (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hJ : ListsPairs J w) (hk : k ∈ₘ w) (A mu : M) :
    ∃ a, Closed a c w ∧ InnerProbe J A mu c w k a := by
  obtain ⟨i,d,_,_,hpair⟩ := hJ.read hk
  by_cases h : ∃ a, Closed a c w ∧ Sub a A ∧ PositiveAt mu a i d
  · obtain ⟨a,ha,hsub,hpos⟩ := h
    exact ⟨a,ha,i,d,hpair,hsub,fun _ _ _ _ => hpos⟩
  · obtain ⟨z,hz⟩ := Z.empty
    have hz' : Closed z c w := ⟨fun t ht => (hz _ ht).elim,c,
      fun t => ⟨fun ht => ⟨ht,hz t⟩,And.left⟩,full_open hw hc⟩
    exact ⟨z,hz',i,d,hpair,fun t ht => (hz _ ht).elim,
      fun b hb hsub hpos => (h ⟨b,hb,hsub,hpos⟩).elim⟩

theorem outer_probe (hw : Omega w) (hc : CantorSpace c w) (ha : Sub A c)
    (hJ : ListsPairs J w) (hk : k ∈ₘ w) (mu : M) :
    ∃ a, OpenIn a c w ∧ OuterProbe J A mu c w k a := by
  obtain ⟨i,d,_,_,hpair⟩ := hJ.read hk
  by_cases h : ∃ a, OpenIn a c w ∧ Sub A a ∧ ¬ PositiveAt mu a i d
  · obtain ⟨a,ho,hsub,hn⟩ := h
    exact ⟨a,ho,i,d,hpair,hsub,fun _ _ _ hpos => (hn hpos).elim⟩
  · exact ⟨c,full_open hw hc,i,d,hpair,ha,
      fun b hb hsub _ => Classical.byContradiction fun hn => h ⟨b,hb,hsub,hn⟩⟩

theorem inner_sequence (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hW : ListsWords W w) (hJ : ListsPairs J w) (A mu : M) :
    ∃ f, Graph f w ∧ ∀ k a, Get f k a → Closed a c w ∧ InnerProbe J A mu c w k a := by
  obtain ⟨s,hs⟩ := Z.power c
  obtain ⟨p,hp⟩ := Z.product w s
  obtain ⟨R,_,hR⟩ := Z.relation hp (fun e =>
    InnerProbe (e (par J)) (e (par A)) (e (par mu)) (e (par c)) (e (par w)) (e fstV) (e sndV))
    (by apply innerProbeD)
  change ∀ k a, Get R k a ↔ k ∈ₘ w ∧ a ∈ₘ s ∧ InnerProbe J A mu c w k a at hR
  obtain ⟨f,hf,he⟩ := choose_closed Z hw ad hc hW (R := R) (by
    intro k hk
    obtain ⟨a,ha,h⟩ := inner_probe Z hw hc hJ hk A mu
    exact ⟨a,ha,(hR k a).mpr ⟨hk,(hs a).mpr ha.1,h⟩⟩)
  exact ⟨f,hf,fun k a h => ⟨(he k a h).1,((hR k a).mp (he k a h).2).2.2⟩⟩

theorem outer_sequence (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (ha : Sub A c) (hW : ListsWords W w) (hJ : ListsPairs J w) (mu : M) :
    ∃ g, Graph g w ∧ ∀ k a, Get g k a → OpenIn a c w ∧ OuterProbe J A mu c w k a := by
  obtain ⟨s,hs⟩ := Z.power c
  obtain ⟨p,hp⟩ := Z.product w s
  obtain ⟨R,_,hR⟩ := Z.relation hp (fun e =>
    OuterProbe (e (par J)) (e (par A)) (e (par mu)) (e (par c)) (e (par w)) (e fstV) (e sndV))
    (by apply outerProbeD)
  change ∀ k a, Get R k a ↔ k ∈ₘ w ∧ a ∈ₘ s ∧ OuterProbe J A mu c w k a at hR
  obtain ⟨g,hg,he⟩ := choose_open Z hw ad hc hW (R := R) (by
    intro k hk
    obtain ⟨a,ho,h⟩ := outer_probe hw hc ha hJ hk mu
    exact ⟨a,ho,(hR k a).mpr ⟨hk,(hs a).mpr ho.1,h⟩⟩)
  exact ⟨g,hg,fun k a h => ⟨(he k a h).1,((hR k a).mp (he k a h).2).2.2⟩⟩

#check inner_sequence
#check outer_sequence
#print axioms full_open
#print axioms innerProbeD
#print axioms outerProbeD
#print axioms inner_probe
#print axioms outer_probe
#print axioms inner_sequence
#print axioms outer_sequence
end DMeasure
end IU.SmallTests
