import IU892DColorBank

/-! Read a labeled rectangle at the original u(x). A position
accepts exactly when at least one usable bin received that color. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


variable {U T H N A B E X : M}
theorem match_iff (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (ht : MapTo t X c) (hu : MapTo u H c) (hz : ¬ EmptySet z)
    (hv : Get u x v) (hb : Binary b) (hk : k ∈ₘ w) (hT : PowerOf T k b)
    (hF : MapTo F T A) (hN : ColorTest N F a c mu d j w) :
    NonmeagerTest z t u N x U c w ↔
      v ∈ₘ a ∧ ∃ p s, Get F p s ∧ Sub s v ∧ Usable t x U p c w := by
  obtain ⟨q,hq⟩ := Z.test_section z t u N x U
  rw [NonmeagerTest.read Z hq]
  constructor
  · intro hn
    obtain ⟨e,he,good⟩ := Growth.avoid_bad_bins Z hw ad hc t x U
    have witness : ∃ y, y ∈ₘ q ∧ ¬ y ∈ₘ e := by
      by_contra h
      exact hn (he.down (fun y hy => Classical.byContradiction fun he' => h ⟨y,hy,he'⟩))
    obtain ⟨y,hy,hye⟩ := witness
    obtain ⟨hyU,r,hr,h⟩ := (hq y).mp hy
    rcases h with h|⟨_,v',hv',hrv⟩
    · exact (hz h.1).elim
    have ev := hu.single hv' hv
    subst v'
    obtain ⟨_,hva,p,s,hp,hpr,hsv⟩ := (hN.2.1 r v).mp hrv
    have word : Word p w := ⟨b,k,hb,hk,(hT p).mp (hF.1.domain hp)⟩
    exact ⟨hva,p,s,hp,hsv,good y r hyU hye hr p word hpr⟩
  · rintro ⟨hva,p,s,hp,hsv,r,hr,hn⟩ hq'
    apply hn
    apply hq'.down
    intro y hy
    obtain ⟨hU',v',hv',hpv'⟩ := (hr y).mp hy
    exact (hq y).mpr ⟨hU',v',hv',.inr ⟨hz,v,hv,(hN.2.1 v' v).mpr
      ⟨hv'.range ht,hva,p,s,hp,hpv',hsv⟩⟩⟩

theorem read_test_at (h : ReadBank A B z t u U H c w)
    (hf : ListAt A j k f) (hg : ListAt B j k g)
    (hi : Get f i N) (hi' : Get g i E) : AcceptanceSet E z t u N U H c w := by
  obtain ⟨e,he,hf⟩ := hf
  obtain ⟨v,hv,hg⟩ := hg
  obtain ⟨_,_,_,_,_,hr⟩ := (h.2 j e v he hv).2 k _ _ hf hg
  exact hr _ _ _ hi hi'

#check match_iff
#print axioms match_iff
#print axioms read_test_at
end DMeasure
end IU.SmallTests
