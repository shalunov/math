import IU892DUnaryCodePred
import IU892DPairIter

/-! Every retained unary test is open because it is a union of the
level cylinders whose label is zero. Code the whole retained list by
one instance of internal separation and characteristic-function coding. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
open Paste
universe u
variable {M : Type u} [L.Structure M]
variable {J W c w y m L i E q mu j k : M}

theorem uEntry_read (Z : ZF M) (hw : Omega w) (hJ : ListsPairs J w) (hW : ListsWords W w)
    (hm : m ∈ₘ w) (hL : Graph L m) (hy : ∀ l, l ∈ₘ w → (Marked y l ↔ UTag J W c L l))
    (hE : Get L i E) (ho : OpenIn E c w) : UEntry J W c y i E := by
  intro x
  constructor
  · intro hx
    obtain ⟨s,hs,hsx,hsub⟩ := ho.2 x hx
    obtain ⟨n,hn⟩ := (hW.2 s).mpr hs
    obtain ⟨t,ht⟩ := Z.succ n
    have htw := hw.1.2 n t (hW.1.domain hn) ht
    obtain ⟨l,hl⟩ := hJ.hit Z (hw.closed Z hm i (hL.domain hE)) htw
    obtain ⟨_,hg,_⟩ := id hl
    exact ⟨ho.1 x hx,l,t,n,s,hl,(hy l (hJ.1.domain hg)).mpr
      ⟨i,t,E,hl,hE,.inr ⟨n,s,ht,hn,hsub⟩⟩,ht,hn,hsx⟩
  · rintro ⟨hxc,l,t,n,s,hl,hmark,ht,hn,hsx⟩
    obtain ⟨_,hg,_⟩ := id hl
    obtain ⟨i',t',E',hl',hE',h⟩ := (hy l (hJ.1.domain hg)).mp hmark
    obtain ⟨ei,et⟩ := hl.unique hl' hJ
    subst i' t'
    have eE := hL.2.2 i E' E hE' hE
    subst E'
    rcases h with hz | ⟨n',s',ht',hn',hsub⟩
    · exact (hz n ((ht n).mpr (.inr rfl))).elim
    · have en := Pairing.pred_eq Z ht' ht
      subst n'
      have es := hW.1.2.2 n s' s hn' hn
      subst s'
      exact hsub x hxc hsx

theorem code_open_list (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hJ : ListsPairs J w) (hW : ListsWords W w) (hm : m ∈ₘ w) (hL : Graph L m)
    (ho : ∀ i E, Get L i E → OpenIn E c w) : ∃ y, y ∈ₘ c ∧ UCode J W c y L := by
  obtain ⟨y,hy,read⟩ := marked_real Z hc
    (fun e => UTag (e (param J)) (e (param W)) (e (param c)) (e (param L)) (e arg))
    (by apply uTagD)
  change ∀ l, l ∈ₘ w → (Marked y l ↔ UTag J W c L l) at read
  have entry (i E : M) (hE : Get L i E) : UEntry J W c y i E :=
    uEntry_read Z hw hJ hW hm hL read hE (ho i E hE)
  refine ⟨y,hy,fun p => ?_⟩
  constructor
  · intro hp
    obtain ⟨i,E,hi,eq⟩ := hL.1 p hp
    obtain ⟨z,hz,hzw⟩ := hw.1.1
    obtain ⟨l,hl⟩ := hJ.hit Z (hw.closed Z hm i hi) hzw
    obtain ⟨_,hg,_⟩ := id hl
    have hE : Get L i E := ⟨p,eq,hp⟩
    exact ⟨i,E,eq,⟨l,z,hl,hz,(read l (hJ.1.domain hg)).mpr
      ⟨i,z,E,hl,hE,.inl hz⟩⟩,entry i E hE⟩
  · rintro ⟨i,E,eq,⟨l,_,hl,_,hmark⟩,he⟩
    obtain ⟨_,hg,_⟩ := id hl
    obtain ⟨i',_,E',hl',hE',_⟩ := (read l (hJ.1.domain hg)).mp hmark
    have ei := (hl.unique hl' hJ).1
    subst i'
    have eE : E' = E := Z.ext fun x => (entry i E' hE' x).trans (he x).symm
    exact (eq.read Z L).mp (eE ▸ hE')

theorem unary_code (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hJ : Paste.ListsPairs J w) (hW : Paste.ListsWords W w) (hk : k ∈ₘ w)
    (h : UnarySlot L q c mu j w k) : ∃ y, y ∈ₘ c ∧ UCode J W c y L := by
  obtain ⟨b,T,z,R,hb,hT,_,raw,cond⟩ := h
  obtain ⟨F,n,g,hF,_,_,hR,hg,_,_,hread⟩ := raw
  obtain ⟨_,m,u,_,hm,_,hL,hu,_,_,hkeep⟩ := cond
  apply code_open_list Z hw hc hJ hW hm hL
  intro i E hE
  obtain ⟨p,hp⟩ := hu.total (hL.domain hE)
  have hRE := hkeep i p E hp hE
  obtain ⟨f,hf⟩ := hg.total (hR.domain hRE)
  obtain ⟨test,hborel⟩ := hread p f E hf hRE
  refine ⟨hborel.1,fun x hx => ?_⟩
  obtain ⟨_,s,hs,hsx⟩ := (test x).mp hx
  have hst := ((hF f).mp (hg.range hf)).1.domain hs
  exact ⟨s,⟨b,k,hb,hk,(hT s).mp hst⟩,hsx,fun v hv hsv =>
    (test v).mpr ⟨hv,s,hs,hsv⟩⟩

#check unary_code
#print axioms uEntry_read
#print axioms code_open_list
#print axioms unary_code
end IU.SmallTests.DMeasure
