import IU892MCategory
import IU892DEnvelopeProbes
import IU892DPairFinal

/-! The countable union of the chosen closed lower bounds dominates
all closed lower bounds in measure. The countable intersection of
the chosen open upper bounds lies below all open upper bounds in
measure. No regularity of the intermediate set is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

open DMeasure Paste
variable {w c A mu W J f g a i d : M}

theorem PositiveAt.ratCode (hm : Probability mu c w) (h : PositiveAt mu a i d) :
    RatCode i d w := by
  obtain ⟨_,_,_,hcut,_⟩ := hm
  obtain ⟨r,hr,hp⟩ := h
  exact ((hcut a r hr).record hp).1

theorem DMeasure.lower_extremum (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (hJ : ListsPairs J w)
    (hf : Graph f w) (h : ∀ k a, Get f k a → Closed a c w ∧ InnerProbe J A mu c w k a) :
    ∃ l, SeqUnion l f w ∧ BorelSet l c w ∧ Sub l A ∧
      ∀ b i d, Closed b c w → Sub b A → PositiveAt mu b i d → PositiveAt mu l i d := by
  obtain ⟨l,hl⟩ := Z.collect hf
  have hbor := BorelSet.seq hl hf (fun k a ha => closed_borel Z hw hc (h k a ha).1)
  refine ⟨l,hl,hbor,?_,?_⟩
  · intro x hx
    obtain ⟨k,a,_,ha,hx⟩ := (hl x).mp hx
    obtain ⟨_,_,_,hsub,_⟩ := (h k a ha).2
    exact hsub x hx
  · intro b i d hb hba hp
    obtain ⟨hi,hd,_⟩ := hp.ratCode hm
    obtain ⟨k,hk⟩ := hJ.hit Z hi hd
    have hkw : k ∈ₘ w := by
      obtain ⟨_,hg,_⟩ := hk
      exact hJ.1.domain hg
    obtain ⟨a,ha⟩ := hf.2.1 _ hkw
    obtain ⟨hclosed,i',d',hpair,_,hprobe⟩ := h k a ha
    obtain ⟨rfl,rfl⟩ := hk.unique hpair hJ
    have hal : Sub a l := fun x hx => (hl x).mpr ⟨k,a,hkw,ha,hx⟩
    exact hm.mono Z hw (closed_borel Z hw hc hclosed) hbor hal (hprobe b hb hba hp)

theorem DMeasure.upper_extremum (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (ha : Sub A c) (hm : Probability mu c w) (hJ : ListsPairs J w)
    (hg : Graph g w) (h : ∀ k a, Get g k a → OpenIn a c w ∧ OuterProbe J A mu c w k a) :
    ∃ u, MeetIn u c g w ∧ BorelSet u c w ∧ Sub A u ∧
      ∀ b i d, OpenIn b c w → Sub A b → PositiveAt mu u i d → PositiveAt mu b i d := by
  obtain ⟨u,hu⟩ := Z.meet c g w
  have hbor := meet_borel Z hg (fun k a h' => open_borel Z hw hc (h k a h').1) hu
  refine ⟨u,hu,hbor,?_,?_⟩
  · intro x hx
    refine (hu x).mpr ⟨ha x hx,fun k a _ hka => ?_⟩
    obtain ⟨_,_,_,hsub,_⟩ := (h k a hka).2
    exact hsub x hx
  · intro b i d hb hab hp
    obtain ⟨hi,hd,_⟩ := hp.ratCode hm
    obtain ⟨k,hk⟩ := hJ.hit Z hi hd
    have hkw : k ∈ₘ w := by
      obtain ⟨_,hk',_⟩ := hk
      exact hJ.1.domain hk'
    obtain ⟨a,hka⟩ := hg.2.1 _ hkw
    obtain ⟨hop,i',d',hpair,_,hprobe⟩ := h k a hka
    obtain ⟨rfl,rfl⟩ := hk.unique hpair hJ
    have hua : Sub u a := fun x hx => ((hu x).mp hx).2 k a hkw hka
    exact hprobe b hb hab (hm.mono Z hw hbor (open_borel Z hw hc hop) hua hp)

/-- The actual internal lower and upper sequences are retained. -/
theorem coded_envelopes (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (ha : Sub A c) (hm : Probability mu c w) :
    ∃ l u f g, Graph f w ∧ Graph g w ∧
      (∀ k b, Get f k b → Closed b c w ∧ Sub b A) ∧
      (∀ k b, Get g k b → OpenIn b c w ∧ Sub A b) ∧
      SeqUnion l f w ∧ MeetIn u c g w ∧ BorelSet l c w ∧ BorelSet u c w ∧ Sub l A ∧ Sub A u ∧
      (∀ b i d, Closed b c w → Sub b A → PositiveAt mu b i d → PositiveAt mu l i d) ∧
      (∀ b i d, OpenIn b c w → Sub A b → PositiveAt mu u i d → PositiveAt mu b i d) := by
  obtain ⟨W,J,_,hW,eW,hJ,eJ,_⟩ := Pairing.enumerations Z hw
  have hwds : ListsWords W w := ⟨hW,eW⟩
  have hprs : ListsPairs J w := ⟨hJ,eJ⟩
  obtain ⟨f,hf,hinner⟩ := inner_sequence Z hw ad hc hwds hprs A mu
  obtain ⟨g,hg,houter⟩ := outer_sequence Z hw ad hc ha hwds hprs mu
  obtain ⟨l,hl,hbl,hlA,hmax⟩ := lower_extremum Z hw hc hm hprs hf hinner
  obtain ⟨u,hu,hbu,hAu,hmin⟩ := upper_extremum Z hw hc ha hm hprs hg houter
  refine ⟨l,u,f,g,hf,hg,?_,?_,hl,hu,hbl,hbu,hlA,hAu,hmax,hmin⟩
  · intro k b hb
    obtain ⟨hcl,_,_,_,hsub,_⟩ := hinner k b hb
    exact ⟨hcl,hsub⟩
  · intro k b hb
    obtain ⟨hop,_,_,_,hsub,_⟩ := houter k b hb
    exact ⟨hop,hsub⟩

theorem measure_envelopes (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (ha : Sub A c) (hm : Probability mu c w) :
    ∃ l u, BorelSet l c w ∧ BorelSet u c w ∧ Sub l A ∧ Sub A u ∧
      (∀ b i d, DMeasure.Closed b c w → Sub b A → PositiveAt mu b i d → PositiveAt mu l i d) ∧
      (∀ b i d, OpenIn b c w → Sub A b → PositiveAt mu u i d → PositiveAt mu b i d) := by
  obtain ⟨l,u,_,_,_,_,_,_,_,_,h⟩ := coded_envelopes Z hw ad hc ha hm
  exact ⟨l,u,h⟩

#check DMeasure.lower_extremum
#check DMeasure.upper_extremum
#check coded_envelopes
#check measure_envelopes
#print axioms PositiveAt.ratCode
#print axioms DMeasure.lower_extremum
#print axioms DMeasure.upper_extremum
#print axioms coded_envelopes
#print axioms measure_envelopes
end IU.SmallTests
