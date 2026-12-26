import IU892DColorCodePred

/-! Mark a triple precisely when the labeling at that list position
assigns the specified color to the specified bin. The construction
uses one internal real and includes positions with empty tests. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
open Paste
universe u
variable {M : Type u} [L.Structure M]
variable {J W a c y L w b k n T H mu d j i t s F m g N : M}

theorem PairAddress.unique {i' t' s' : M} (hJ : ListsPairs J w) (hW : ListsWords W w)
    (h : PairAddress J W k i t s) (h' : PairAddress J W k i' t' s') :
    i = i' ∧ t = t' ∧ s = s' := by
  obtain ⟨p,l,r,hp,hlr,ht,hs⟩ := h
  obtain ⟨p',l',r',hp',hlr',ht',hs'⟩ := h'
  obtain ⟨ei,ep⟩ := hp.unique hp' hJ
  subst p'
  obtain ⟨el,er⟩ := hlr.unique hlr' hJ
  subst l' r'
  exact ⟨ei,hW.1.2.2 l t t' ht ht',hW.1.2.2 r s s' hs hs'⟩

theorem pair_marks (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hJ : ListsPairs J w) (hW : ListsWords W w)
    (hb : Binary b) (hk : k ∈ₘ w) (hn : n ∈ₘ w) (hT : PowerOf T k b) (hH : PowerOf H n b)
    (hF : PowerOf F T H) (hm : m ∈ₘ w) (hg : MapTo g m F) :
    ∃ y, y ∈ₘ c ∧ ∀ i t s, MarkedPair J W y i t s ↔ ∃ f, Get g i f ∧ Get f t s := by
  obtain ⟨y,hy,read⟩ := marked_real Z hc (fun e =>
    ∃ i t s f, PairAddress (e (param J)) (e (param W)) (e arg) i t s ∧
      Get (e (param g)) i f ∧ Get f t s)
    (by
      apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply pairAddressD
      apply D.conj; apply D.Get; apply D.Get)
  change ∀ l, l ∈ₘ w → (Marked y l ↔
    ∃ i t s f, PairAddress J W l i t s ∧ Get g i f ∧ Get f t s) at read
  refine ⟨y,hy,fun i t s => ?_⟩
  constructor
  · rintro ⟨l,hl,hmark⟩
    have hlw : l ∈ₘ w := by
      obtain ⟨_,_,_,⟨_,he,_⟩,_⟩ := id hl
      exact hJ.1.domain he
    obtain ⟨i',t',s',f,hl',hf,he⟩ := (read l hlw).mp hmark
    obtain ⟨ei,et,es⟩ := hl.unique hJ hW hl'
    subst i' t' s'
    exact ⟨f,hf,he⟩
  · rintro ⟨f,hf,he⟩
    have hmap := (hF f).mp (hg.range hf)
    obtain ⟨u,hu⟩ := (hW.2 t).mpr ⟨b,k,hb,hk,(hT t).mp (hmap.1.domain he)⟩
    obtain ⟨v,hv⟩ := (hW.2 s).mpr ⟨b,n,hb,hn,(hH s).mp (hmap.range he)⟩
    obtain ⟨p,hp⟩ := hJ.hit Z (hW.1.domain hu) (hW.1.domain hv)
    obtain ⟨q,hq,_⟩ := id hp
    obtain ⟨l,hl⟩ := hJ.hit Z (hw.closed Z hm i (hg.1.domain hf)) (hJ.1.domain hq)
    obtain ⟨_,hl',_⟩ := id hl
    have addr : PairAddress J W l i t s := ⟨p,u,v,hl,hp,hu,hv⟩
    exact ⟨l,addr,(read l (hJ.1.domain hl')).mpr ⟨i,t,s,f,addr,hf,he⟩⟩

theorem color_test_code (Z : ZF M) {f : M} (h : ColorTest N f a c mu d j w)
    (hmark : ∀ t s, MarkedPair J W y i t s ↔ Get f t s) : TestCode J W a c y i N := by
  intro q
  constructor
  · intro hq
    obtain ⟨p,hp,hs,_⟩ := h.1
    obtain ⟨x,z,_,_,eq⟩ := (hp q).mp (hs q hq)
    obtain ⟨hx,hz,t,s,hf,htx,hsz⟩ := (h.2.1 x z).mp ((eq.read Z N).mpr hq)
    exact ⟨x,z,eq,hx,hz,t,s,(hmark t s).mpr hf,htx,hsz⟩
  · rintro ⟨x,z,eq,hx,hz,t,s,hm,htx,hsz⟩
    exact (eq.read Z N).mp ((h.2.1 x z).mpr ⟨hx,hz,t,s,(hmark t s).mp hm,htx,hsz⟩)

theorem list_code (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hJ : Paste.ListsPairs J w) (hW : Paste.ListsWords W w) (hb : Binary b)
    (hk : k ∈ₘ w) (hn : n ∈ₘ w) (hT : PowerOf T k b) (hH : PowerOf H n b)
    (h : ColorList L T H a c mu d j w) : ∃ y, y ∈ₘ c ∧ ListCode J W a c y L := by
  obtain ⟨F,m,g,hF,hm,_,hL,hg,_,_,tests⟩ := h
  obtain ⟨y,hy,hmark⟩ := pair_marks Z hw hc hJ hW hb hk hn hT hH hF hm hg
  have decode (i f N : M) (hf : Get g i f) (hN : Get L i N) : TestCode J W a c y i N := by
    refine color_test_code Z (tests i f N hf hN) (fun t s => (hmark i t s).trans ?_)
    constructor
    · rintro ⟨f',hf',e⟩
      exact hg.single hf' hf ▸ e
    · exact fun e => ⟨f,hf,e⟩
  obtain ⟨R,hR,_⟩ := enumerate_bins Z hw hb hk hT
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨t,ht⟩ := hR.total hz
  refine ⟨y,hy,fun p => ?_⟩
  constructor
  · intro hp
    obtain ⟨i,N,hi,eq⟩ := hL.1 p hp
    obtain ⟨f,hf⟩ := hg.total hi
    obtain ⟨s,hs⟩ := ((hF f).mp (hg.range hf)).total (hR.range ht)
    exact ⟨i,N,eq,⟨t,s,(hmark i t s).mpr ⟨f,hf,hs⟩⟩,decode i f N hf ⟨p,eq,hp⟩⟩
  · rintro ⟨i,N,eq,⟨t',s,ht'⟩,hN⟩
    obtain ⟨f,hf,_⟩ := (hmark i t' s).mp ht'
    obtain ⟨N',hN'⟩ := hL.2.1 i (hg.1.domain hf)
    have dec := decode i f N' hf hN'
    have e : N' = N := Z.ext fun q => (dec q).trans (hN q).symm
    exact (eq.read Z L).mp (e ▸ hN')

#check list_code
#print axioms PairAddress.unique
#print axioms pair_marks
#print axioms color_test_code
#print axioms list_code
end IU.SmallTests.DMeasure
