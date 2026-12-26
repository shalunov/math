import IU892DFixed
import IU892DColorCode
import IU892DUnpair

/-! Countable choice of real codes for all budget and level pairs.
The palette depends only on the budget. The list remains indexed by
all labelings even if decoding gives duplicate relations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


open Paste
variable {J W Q X Y R A L : M}

def Request (J Q a c mu w i L : M) : Prop :=
  ∃ p k d, PairAt J i p k ∧ Get Q p d ∧ Planned L a c mu d w k

theorem requestD {α : Type*} (J Q a c mu w i L : α) :
    D fun e : α → M => Request (e J) (e Q) (e a) (e c) (e mu) (e w) (e i) (e L) := by
  unfold Request
  apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply dPairAt; apply D.conj
  apply D.Get; apply D.Planned

theorem request_lengths (h : Request J Q a c mu w i L) :
    ∃ b, b ∈ₘ w ∧ Positive b ∧ Graph L b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,b,_,_,hb,hp,hL,_⟩ := h
  exact ⟨b,hb,hp,hL⟩

theorem list_container (Z : ZF M) (hw : Omega w) (c : M) :
    ∃ V, ∀ J Q a mu i L, Request J Q a c mu w i L → L ∈ₘ V := by
  obtain ⟨p,hp⟩ := Z.product c c
  obtain ⟨s,hs⟩ := Z.power p
  obtain ⟨u,hu⟩ := Z.product w s
  obtain ⟨V,hV⟩ := Z.power u
  refine ⟨V,?_⟩
  intro J Q a mu i L h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,m,g,_,hm,_,hL,hg,_,_,ht⟩ := h
  apply (hV L).mpr
  intro q hq
  obtain ⟨j,N,hj,op⟩ := hL.1 _ hq
  obtain ⟨f,hf⟩ := hg.total hj
  have sub := test_sub hp (ht j f N hf ⟨q,op,hq⟩).1
  exact hu.get (hw.closed Z hm _ hj) ((hs _).mpr sub) op

theorem requests (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : BorelSet a c w)
    (ht : ∀ x s, x ∈ₘ a → Singleton s x → NullBorel mu s c w)
    (hJ : ListsPairs J w) (hQ : MapTo Q w w) :
    ∃ F, Graph F w ∧ ∀ i L, Get F i L → Request J Q a c mu w i L := by
  obtain ⟨W,_,_,hW,hW',_⟩ := Pairing.enumerations Z hw
  obtain ⟨p,hp⟩ := Z.product w c
  obtain ⟨R,_,hr⟩ := Z.relation hp (fun e => ∃ l,
    Request (e (par J)) (e (par Q)) (e (par a)) (e (par c)) (e (par mu))
      (e (par w)) (e fstV) l ∧ ListCode (e (par J)) (e (par W)) (e (par a)) (e (par c)) (e sndV) l)
    (by apply D.ex; apply D.conj; apply requestD; apply listCodeD)
  change ∀ i y, Get R i y ↔ i ∈ₘ w ∧ y ∈ₘ c ∧
    ∃ l, Request J Q a c mu w i l ∧ ListCode J W a c y l at hr
  obtain ⟨Y,hY,hchoose⟩ := choose_reals Z hw ad hc (A := R) (by
    intro i hi
    obtain ⟨m,k,hm',hk,hpair⟩ := hJ.read hi
    obtain ⟨d,hd⟩ := hQ.total hm'
    obtain ⟨L,hL⟩ := planned_exists Z hw hc hm ha ht (hQ.range hd) hk
    obtain ⟨b,n,H,j,T,⟨_,hb,hn,_,_,hH⟩,hT,hl⟩ := id hL
    obtain ⟨y,hy,code⟩ := list_code Z hw hc hJ ⟨hW,hW'⟩ hb hk hn hT hH hl
    exact ⟨y,hy,(hr i y).mpr ⟨hi,hy,L,⟨m,k,d,hpair,hd,hL⟩,code⟩⟩)
  obtain ⟨V,hV⟩ := list_container Z hw c
  obtain ⟨F,hF,he⟩ := Z.makeMap w V (fun e => ∃ y, Get (e (par Y)) (e fstV) y ∧
      ListCode (e (par J)) (e (par W)) (e (par a)) (e (par c)) y (e sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply listCodeD) (by
      intro i hi
      obtain ⟨y,hy⟩ := hY.total hi
      obtain ⟨_,_,L,hL,code⟩ := (hr i y).mp (hchoose _ _ hy)
      refine ⟨L,⟨hV _ _ _ _ _ _ hL,y,hy,code⟩,?_⟩
      rintro L' ⟨_,y',hy',code'⟩
      have e := hY.single hy' hy
      subst y'
      exact ListCode.unique Z code' code)
  change ∀ i l, Get F i l → ∃ y, Get Y i y ∧ ListCode J W a c y l at he
  refine ⟨F,hF.1,?_⟩
  intro i L h
  obtain ⟨y,hy,code⟩ := he i L h
  obtain ⟨_,_,L',hL',code'⟩ := (hr i y).mp (hchoose _ _ hy)
  exact code'.unique Z code ▸ hL'

theorem color_bank (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : BorelSet a c w)
    (ht : ∀ x s, x ∈ₘ a → Singleton s x → NullBorel mu s c w)
    (hQ : MapTo Q w w) :
    ∃ A, BankAt A w ∧ ∀ i k d L, Get Q i d → ListAt A i k L → Planned L a c mu d w k := by
  obtain ⟨J,hJ,hinj⟩ := Grouped.bijection Z hw
  obtain ⟨F,hF,h⟩ := requests Z hw ad hc hm ha ht hJ hQ
  obtain ⟨A,hA,he⟩ := unpair_bank Z hw hJ hinj hF (fun i l h' => request_lengths (h i l h'))
  refine ⟨A,hA,?_⟩
  rintro i k d L hd ⟨g,hg,hL⟩
  obtain ⟨p,hp⟩ := hJ.hit Z (hQ.1.domain hd) ((hA.2.1 i g hg).domain hL)
  obtain ⟨i',k',d',hp',hd',plan⟩ := h p L ((he p i k L hp).mp ⟨g,hg,hL⟩)
  obtain ⟨rfl,rfl⟩ := hp.unique hp' hJ
  exact hQ.single hd' hd ▸ plan

#check color_bank
#print axioms color_bank
end DMeasure
end IU.SmallTests
