import IU892DBaireCatChain

/-! Baire category for the Cantor space of the membership model.
Separation on omega times two turns the increasing union of words into
one real of that very model. No choice principle is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.BaireCat
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c W F A s t R d f i j k n a b x y z p q : M}

theorem same_binary (Z : ZF M) (ha : Binary a) (hb : Binary b) : a = b := by
  obtain ⟨z,o,hz,ho,ha⟩ := ha
  obtain ⟨z',o',hz',ho',hb⟩ := hb
  have ez := Z.uniqEmpty hz' hz
  subst z'
  have eo := BM.succ_eq Z ho' ho
  subst o'
  exact BM.succ_eq Z ha hb

theorem limit_real (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hW : Graph W w) (hWr : ∀ s, (∃ i, Get W i s) ↔ Word s w) (hR : Graph R w)
    (total : ∀ i, i ∈ₘ w → ∃ t, At W R i t) (step : Advances W R F) :
    ∃ x, x ∈ₘ c ∧ ∀ i t, At W R i t → Sub t x := by
  obtain ⟨b,hb,hc⟩ := hc
  have mono := monotone Z hw hW hR total step
  have single (k a v : M) (ha : ∃ i t, At W R i t ∧ Get t k a)
      (hv : ∃ i t, At W R i t ∧ Get t k v) : a = v := by
    obtain ⟨i,s,hs,hsa⟩ := ha
    obtain ⟨j,t,ht,htv⟩ := hv
    obtain ⟨_,_,_,_,hs'⟩ := hs.word hWr
    obtain ⟨_,_,_,_,ht'⟩ := ht.word hWr
    rcases hw.trichotomy Z (hs.domain hR) (ht.domain hR) with h | h | h
    · exact ht'.single (BM.sub_read (mono j (ht.domain hR) t ht i s h hs) hsa) htv
    · subst j
      have e := hs.unique hW hR ht
      subst s
      exact ht'.single hsa htv
    · exact hs'.single hsa (BM.sub_read (mono i (hs.domain hR) s hs j t h ht) htv)
  obtain ⟨x,hx,he⟩ := Z.makeMap w b (fun e =>
    ∃ i t, At (e (par W)) (e (par R)) i t ∧ Get t (e fstV) (e sndV))
    (by apply D.ex; apply D.ex; apply D.conj; apply atD; apply D.Get) (by
      intro k hk
      obtain ⟨s,hs⟩ := total k hk
      obtain ⟨i,hi⟩ := Z.succ k
      obtain ⟨t,ht,_,⟨a,ha⟩,_⟩ := step k i s hs hi
      obtain ⟨b',_,hb',_,hm⟩ := ht.word hWr
      have e := same_binary Z hb' hb
      subst b'
      exact ⟨a,⟨hm.range ha,i,t,ht,ha⟩,fun v hv => single k v a hv.2 ⟨i,t,ht,ha⟩⟩)
  change ∀ k a, Get x k a → ∃ i t, At W R i t ∧ Get t k a at he
  refine ⟨x,(hc x).mpr hx,fun i t ht p hp => ?_⟩
  obtain ⟨_,n,_,hn,hm⟩ := ht.word hWr
  obtain ⟨k,a,hk,hop⟩ := hm.1.1 p hp
  obtain ⟨v,hv⟩ := hx.total (hw.closed Z hn k hk)
  have e := single k v a (he k v hv) ⟨i,t,ht,p,hop,hp⟩
  subst v
  exact (hop.read Z x).mp hv

#check limit_real
#print axioms same_binary
#print axioms limit_real
end IU.SmallTests.BaireCat

namespace IU.SmallTests
open BaireCat
universe u
variable {M : Type u} [L.Structure M] {w c W s A : M}

theorem cantor_baire (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hW : Graph W w) (hWr : ∀ s, (∃ i, Get W i s) ↔ Word s w)
    (hs : Word s w) (hm : MeagerIn A c w) :
    ∃ x, x ∈ₘ c ∧ Sub s x ∧ ¬ x ∈ₘ A := by
  obtain ⟨_,F,hF,hn,hcov⟩ := hm
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨R,hR,init,total,step⟩ := trajectory Z hw hW hWr hF hn hz hzw hs
  obtain ⟨x,hx,hsub⟩ := limit_real Z hw hc hW hWr hR total step
  refine ⟨x,hx,hsub z s init,fun h => ?_⟩
  obtain ⟨i,b,hb,hxb⟩ := hcov x h
  obtain ⟨t,ht⟩ := total i (hF.domain hb)
  obtain ⟨j,hj⟩ := Z.succ i
  obtain ⟨u,hu,_,_,hav⟩ := step i j t ht hj
  exact hav b hb x hxb (hsub j u hu)

#check cantor_baire
#print axioms cantor_baire
end IU.SmallTests
