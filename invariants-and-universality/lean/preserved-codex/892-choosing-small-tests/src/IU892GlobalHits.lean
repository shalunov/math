import IU892ChosenEvents
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

include Z hw ad hc in
theorem global_hits (hp : Prefix P n c w) (hH : PowerOf H n c)
    (hA : BankAt A w) (r : Ready A P n H z t c w) :
    ∃ F Y, Graph F w ∧ (∀ j E, Get F j E →
      ∃ k i l, ListAt A j k l ∧ Get l i E) ∧
      Large P n Y c w ∧ ∀ x, MapTo x n c → x ∈ₘ Y → Survives F z t x c w := by
  obtain ⟨J,hJ,inj⟩ := bijection Z hw
  obtain ⟨W,words,tail⟩ := repeated_words Z hw hJ
  obtain ⟨F,hF,code⟩ := family Z hw words hJ inj hA z t H c
  obtain ⟨G,K,hG,hK,sel⟩ := grouped_choices Z hw ad (ordered_selection Z hw ad hc hp)
    hF (fun _ _ e => (code _ _ e).1)
    (fun _ _ e => ready_limiting Z hw hp hH hA r hJ words (hF.domain e) (code _ _ e))
  obtain ⟨g,mg⟩ := merge Z hJ hG (by
    intro i g hg
    obtain ⟨_,hb⟩ := hF.2.1 i (hG.domain hg)
    obtain ⟨_,hh⟩ := hK.2.1 i (hG.domain hg)
    exact (sel _ _ _ _ hb hg hh).1.1)
  obtain ⟨h,mh⟩ := merge Z hJ hK (by
    intro i h hh
    obtain ⟨_,hb⟩ := hF.2.1 i (hK.domain hh)
    obtain ⟨_,hg⟩ := hG.2.1 i (hK.domain hh)
    exact (sel _ _ _ _ hb hg hh).1.2.1)
  obtain ⟨T,hT,sub,inc⟩ := chosen_events Z hA (mg.picks Z hJ hA hF hG hK code sel mh)
  obtain ⟨D',hD,large,he⟩ := events Z hH hF hG hK sel
  obtain ⟨Y,ly,seen⟩ := ordered_meets Z hw ad hc hp D' hD large
  refine ⟨T,Y,hT,?_,ly,?_⟩
  · intro j E e
    obtain ⟨k,i,l,_,_,p,q⟩ := sub _ _ e
    exact ⟨k,i,l,p,q⟩
  intro x hx xy m mw s hs
  obtain ⟨i,e,high⟩ := tail m mw s hs
  have iw := words.1.domain e
  obtain ⟨V,hV⟩ := hF.2.1 _ iw
  obtain ⟨g',hg⟩ := hG.2.1 _ iw
  obtain ⟨h',hh⟩ := hK.2.1 _ iw
  obtain ⟨a,ha⟩ := hD.2.1 _ iw
  have hit := ((he _ _ _ _ _ ha hV hg hh x).mp (seen x hx xy _ _ ha)).2
  obtain ⟨k,l,v,hk,hgl,hhv,o,b,ho,hb,hxb⟩ := hit
  obtain ⟨j,p⟩ := hJ.hit Z iw hk
  obtain ⟨bank,s',U,R,e',q,hR,read⟩ := code _ _ hV
  obtain rfl := words.1.2.2 _ _ _ e' e
  obtain ⟨d,E,hd,ht⟩ := (read.picks (hR.bank Z hJ hA iw) bank
    (sel _ _ _ _ hV hg hh).1).2.2 _ _ _ hgl hhv
  have acc := read.at_position ⟨d,hd,ht⟩ ⟨o,ho,hb⟩
  obtain ⟨f,hf,hfd⟩ := hd
  exact ⟨j,E,U,high _ _ p,inc _ _ _ _ _ (mg.2 _ _ _ _ _ p hg hgl)
    (mh.2 _ _ _ _ _ p hh hhv) ⟨f,hR.from_global hA hJ p hf,hfd⟩ ht,q,((acc x).mp hxb).2⟩

#print axioms global_hits
end IU892Transfer
