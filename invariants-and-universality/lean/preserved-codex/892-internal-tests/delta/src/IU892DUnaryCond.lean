import IU892DUnaryPred
import IU892DAvoidCard

/-! Restrict the actual list to the budget-retained positions. The
bijection enumerates indices, preserving repeated copies of a test. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c mu R T q z L i j E : M}

theorem condition_list (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (h : RawList R T q z c w) (he : ∃ i E, Get R i E ∧ EmptySet E) (j : M) :
    ∃ L, CondList L R mu j w := by
  obtain ⟨B,hB,_,_,hzero,_⟩ := hm
  obtain ⟨_,m,f,_,hmw,_,hR,hf,_,_,hread⟩ := h
  obtain ⟨I,hI⟩ := Z.cut m (fun e => ∃ E, Get (e (param R)) (e arg) E ∧
    Budget (e (param mu)) E (e (param j))) (by apply D.ex; apply D.conj; apply D.Get; apply D.Budget)
  change ∀ p, p ∈ₘ I ↔ p ∈ₘ m ∧ ∃ E, Get R p E ∧ Budget mu E j at hI
  have retained : Retained I R mu j := by
    intro p
    refine (hI p).trans ⟨And.right,?_⟩
    rintro ⟨E,hE,hb⟩
    exact ⟨hR.domain hE,E,hE,hb⟩
  obtain ⟨n,hn,g,hg,inj,onto⟩ :=
    Avoid.card_subset Z hw hmw (a := I) (fun p hp => ((hI p).mp hp).1)
  have pos : Positive n := by
    obtain ⟨p,E,hE,h_empty⟩ := he
    have budget : Budget mu E j := by
      rintro o _ ⟨r,hr,v,_,hv⟩
      exact hzero E r h_empty hr v hv
    obtain ⟨k,hk⟩ := onto p ((retained p).mpr ⟨E,hE,budget⟩)
    exact ⟨k,hg.1.domain hk⟩
  obtain ⟨L,hL,read⟩ := Z.makeMap n B (fun e => ∃ p,
    Get (e (par g)) (e fstV) p ∧ Get (e (par R)) p (e sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.Get) (by
      intro k hk
      obtain ⟨p,hp⟩ := hg.total hk
      obtain ⟨E,hE,_⟩ := (retained p).mp (hg.range hp)
      obtain ⟨v,hv⟩ := hf.total (hR.domain hE)
      refine ⟨E,⟨(hB E).mpr (hread p v E hv hE).2,p,hp,hE⟩,?_⟩
      rintro E' ⟨_,p',hp',hE'⟩
      have ep := hg.single hp' hp
      subst p'
      exact hR.2.2 _ _ _ hE' hE)
  refine ⟨L,I,n,g,retained,hn,pos,hL.1,hg,inj,onto,fun k p E hp hE => ?_⟩
  obtain ⟨p',hp',hr⟩ := read k E hE
  have ep := hg.single hp' hp
  subst p'
  exact hr

theorem condition_read (h : RawList R T q z c w) (hl : CondList L R mu j w)
    (hi : Get L i E) : BorelSet E c w ∧ Budget mu E j := by
  obtain ⟨_,_,_,_,_,_,hR,hf,_,_,hread⟩ := h
  obtain ⟨_,_,_,retained,_,_,hL,hg,_,_,read⟩ := hl
  obtain ⟨p,hp⟩ := hg.total (hL.domain hi)
  have hE := read i p E hp hi
  obtain ⟨v,hv⟩ := hf.total (hR.domain hE)
  obtain ⟨E',hE',hb⟩ := (retained p).mp (hg.range hp)
  have e := hR.2.2 _ _ _ hE' hE
  subst E'
  exact ⟨(hread p v E hv hE).2,hb⟩

#check condition_list
#check condition_read
#print axioms condition_list
#print axioms condition_read
end DMeasure
end IU.SmallTests
