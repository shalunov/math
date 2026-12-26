import IU892DUnaryPred

/-! One input for each internal labeling of the actual level.
Keep every position even when several labelings give the same set.
A constant nonzero labeling gives the empty test. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c b k T q z o R E f : M}

theorem card_identity (Z : ZF M) (q : M) : CardAs q q := by
  obtain ⟨g,hg,he⟩ := Z.makeMap q q (fun e => e sndV = e fstV) (by apply D.eq)
    (fun i hi => ⟨i,⟨hi,rfl⟩,fun _ h => h.2⟩)
  change ∀ i j, Get g i j → j = i at he
  refine ⟨g,hg,fun i j _ a b => (he i _ a).symm.trans (he j _ b),?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := hg.total hi
  exact ⟨i,he _ _ hj ▸ hj⟩

theorem unary_level (Z : ZF M) (hc : PowerOf c w b) (hT : PowerOf T k b)
    (hf : MapTo f T q) (he : Unary E f z c) : Level E c b k := by
  refine ⟨fun x hx => ((he x).mp hx).1,fun s hs x y hx hy hsx hsy => ?_⟩
  obtain ⟨hxc,t,ht,htx⟩ := (he x).mp hx
  have ht' := (hT t).mp (hf.1.domain ht)
  have hts := prefixes_sub Z ht'.1 hs.1 ((hc x).mp hxc).1.2.2 htx hsx (fun _ h => h)
  exact (he y).mpr ⟨hy,t,ht,fun p hp => hsy p (hts p hp)⟩

theorem raw_list (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w) (hb : Binary b)
    (hk : k ∈ₘ w) (hT : PowerOf T k b) (hz : EmptySet z) (hq : q ∈ₘ w) (hp : Positive q) :
    ∃ R, RawList R T q z c w := by
  obtain ⟨b',hb',hc⟩ := hc
  have eq := BaireCat.same_binary Z hb' hb
  subst b'
  obtain ⟨z',hz',_⟩ := hw.1.1
  have ez := Z.uniqEmpty hz hz'
  subst z
  obtain ⟨F,hF⟩ := Z.maps T q
  obtain ⟨t,ht,htc⟩ := word_card Z hw hb hk hT
  obtain ⟨n,hn,hnp,g,hg,hgi,hgo⟩ := power_card Z hw ht htc hq hp (card_identity Z q) hF
  obtain ⟨v,hv⟩ := Z.power c
  obtain ⟨R,hR,h⟩ := Z.makeMap n v (fun e => ∃ f, Get (e (par g)) (e fstV) f ∧
    Unary (e sndV) f (e (par z')) (e (par c))) (by
      apply D.ex; apply D.conj; apply D.Get; apply D.Unary) (by
      intro i hi
      obtain ⟨f,hf⟩ := hg.total hi
      obtain ⟨E,he⟩ := Z.cut c (fun e => ∃ s, Get (e (param f)) s (e (param z')) ∧
        Sub s (e arg)) (by apply D.ex; apply D.conj; apply D.Get; apply D.sub)
      change Unary E f z' c at he
      refine ⟨E,⟨(hv _).mpr (fun x hx => ((he x).mp hx).1),f,hf,he⟩,?_⟩
      rintro E' ⟨_,f',hf',he'⟩
      have eq := hg.single hf' hf
      subst f'
      exact Z.ext fun x => (he' x).trans (he x).symm)
  change ∀ i E, Get R i E → ∃ f, Get g i f ∧ Unary E f z' c at h
  refine ⟨R,F,n,g,hF,hn,hnp,hR.1,hg,hgi,hgo,?_⟩
  intro i f E hf hE
  obtain ⟨f',hf',he⟩ := h i E hE
  have eq := hg.single hf' hf
  subst f'
  have hlevel := unary_level Z hc hT ((hF _).mp (hg.range hf)) he
  exact ⟨he,hlevel.borel Z hw hb hc hk⟩

theorem raw_has_empty (Z : ZF M) (ho : o ∈ₘ q) (hz : ¬ o = z)
    (h : RawList R T q z c w) : ∃ i E, Get R i E ∧ EmptySet E := by
  obtain ⟨F,n,g,hF,_,_,hR,hg,_,hgo,read⟩ := h
  obtain ⟨f,hf,he⟩ := Z.makeMap T q (fun e => e sndV = e (par o)) (by apply D.eq)
    (fun _ _ => ⟨o,⟨ho,rfl⟩,fun _ h => h.2⟩)
  change ∀ s v, Get f s v → v = o at he
  obtain ⟨i,hi⟩ := hgo f ((hF f).mpr hf)
  obtain ⟨E,hE⟩ := hR.2.1 i (hg.1.domain hi)
  refine ⟨i,E,hE,fun x hx => ?_⟩
  obtain ⟨_,s,hs,_⟩ := ((read i f E hi hE).1 x).mp hx
  exact hz (he s z hs).symm

#check unary_level
#check raw_list
#check raw_has_empty
#print axioms card_identity
#print axioms unary_level
#print axioms raw_list
#print axioms raw_has_empty
end DMeasure
end IU.SmallTests
