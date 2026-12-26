import IU892DCapturePred

/-! Each legal history fixes a word. A narrower word misses all errors for
that history, since the opponent can name any extension on the next move. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace BM
variable {w c r f g h q i j k m n x y z a b s t U W : M}

structure Board (U s w : M) : Prop where
  start : ∀ i, EmptySet i → ∃ f, MapTo f w w ∧ HasBoth U i f s
  word : ∀ i f a, i ∈ₘ w → MapTo f w w → HasBoth U i f a → Word a w
  stable : ∀ i f g a, i ∈ₘ w → MapTo f w w → MapTo g w w → AgreeBefore f g i →
    HasBoth U i f a → HasBoth U i g a
  refineWord : ∀ i j f a t, i ∈ₘ w → Succ j i → MapTo f w w → HasBoth U i f a →
    Word t w → Sub a t → ∃ g b, MapTo g w w ∧ AgreeBefore f g i ∧ HasBoth U j g b ∧ Sub t b

theorem sub_of_ag (Z : ZF M) (hh : Graph h i) (hg : MapTo g w w) (hi : Sub i w)
    (hsub : Sub h f) (he : AgreeBefore f g i) : Sub h g := by
  intro p hp
  obtain ⟨k,a,hk,hop⟩ := hh.1 _ hp
  obtain ⟨b,hb⟩ := hg.total (hi _ hk)
  have e := he k hk a b (sub_read hsub ⟨p,hop,hp⟩) hb
  subst b
  exact (hop.read Z g).mp hb

theorem Board.no_reply (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (B : Board U s w) {e : M} (herr : ErrorSet e U h c w) : Nowhere e c w := by
  refine ⟨fun _ he => ((herr _).mp he).1,fun t ht => ?_⟩
  by_cases hex : ∃ v, v ∈ₘ e ∧ Sub t v
  · obtain ⟨v,hev,htv⟩ := hex
    obtain ⟨hvc,i,f,a,⟨hi,hh⟩,hf,hsub,hA,hav,_⟩ := (herr v).mp hev
    obtain ⟨u,hu,htu,hau⟩ := common_word Z hw hc hvc ht (B.word i f a hi hf hA) htv hav
    obtain ⟨j,hj⟩ := Z.succ i
    obtain ⟨g,b,hg,ag,hb,hub⟩ := B.refineWord i j f a u hi hj hf hA hu hau
    refine ⟨b,B.word j g b (hw.1.2 i j hi hj) hg hb,sub_trans htu hub,?_⟩
    intro y hy hby
    obtain ⟨_,k,p,r,⟨_,hkh⟩,_,_,_,_,bad⟩ := (herr y).mp hy
    have e' := hkh.1.dom_eq Z hh.1
    subst k
    exact bad ⟨j,g,b,hj,hg,sub_of_ag Z hh.1 hg (hw.closed Z hi) hsub ag,hb,hby⟩
  · exact ⟨t,ht,sub_refl _,fun v h m => hex ⟨v,h,m⟩⟩

theorem error_exists (Z : ZF M) (U h c w : M) : ∃ e, ErrorSet e U h c w :=
  Z.cut c (fun v => MissedReply (v (param U)) (v (param h)) (v arg) (v (param w)))
    (by apply D.MissedReply)

theorem Board.errors (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (B : Board U s w) {H : M} (hH : Graph H w)
    (enum : ∀ h, (∃ i, Get H i h) ↔ ∃ n, n ∈ₘ w ∧ MapTo h n w) :
    ∃ e, MeagerIn e c w ∧ ∀ v h i, v ∈ₘ c → Stem h i w → MissedReply U h v w → v ∈ₘ e := by
  obtain ⟨p,hp⟩ := Z.power c
  obtain ⟨F,hF,he⟩ := Z.makeMap w p (fun v => ∃ h, Get (v (par H)) (v fstV) h ∧
      ErrorSet (v sndV) (v (par U)) h (v (par c)) (v (par w)))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.ErrorSet)
    (by
      intro i hi
      obtain ⟨h,hh⟩ := hH.2.1 i hi
      obtain ⟨e,he⟩ := error_exists Z U h c w
      refine ⟨e,⟨(hp e).mpr (fun _ h => ((he _).mp h).1),h,hh,he⟩,?_⟩
      rintro u ⟨_,k,hk,hu⟩
      have eq : k = h := hH.2.2 i k h hk hh
      subst k
      exact Z.ext fun x => (hu x).trans (he x).symm)
  change ∀ i e, Get F i e → ∃ h, Get H i h ∧ ErrorSet e U h c w at he
  obtain ⟨e,he'⟩ := Z.collect hF.1
  refine ⟨e,⟨?_,F,hF.1,?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨_,a,_,ha,hva⟩ := (he' v).mp hv
    exact (hp a).mp (hF.range ha) _ hva
  · intro i a ha
    obtain ⟨_,_,h⟩ := he _ _ ha
    exact B.no_reply Z hw hc h
  · intro v hv
    obtain ⟨i,a,_,ha,hva⟩ := (he' v).mp hv
    exact ⟨i,a,ha,hva⟩
  · intro v h i hv hi hm
    obtain ⟨j,hj⟩ := (enum h).mpr ⟨i,hi⟩
    have hjw := hH.domain hj
    obtain ⟨b,hb⟩ := hF.total hjw
    obtain ⟨k,hk,h⟩ := he _ _ hb
    have eq := hH.2.2 j k _ hk hj
    subst k
    exact (he' v).mpr ⟨j,b,hjw,hb,(h v).mpr ⟨hv,hm⟩⟩

end BM
end IU.SmallTests
