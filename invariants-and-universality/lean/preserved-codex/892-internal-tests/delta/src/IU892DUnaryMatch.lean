import IU892DHalf
import IU892DUnaryCode
import IU892DUnaryRaw
import IU892DUnaryCond

/-! The conditioned lists exist on the original Borel probability,
and a retained position succeeds exactly when it contains a usable bin. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


theorem unary_plan (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (hd : d ∈ₘ w) (hk : k ∈ₘ w) :
    ∃ L, UnaryPlan L d k c mu w := by
  obtain ⟨q,hq⟩ := rate_exists Z hw hd
  obtain ⟨hqw,j,hj,⟨_,y,hy,hyp⟩,_⟩ := id hq
  obtain ⟨b,hb,_⟩ := id hc
  obtain ⟨T,hT⟩ := Z.maps k b
  obtain ⟨z,hz⟩ := Z.empty
  have nyz : y ≠ z := by
    obtain ⟨p,hp⟩ := hyp
    exact fun e => hz p (e ▸ hp)
  obtain ⟨R,hR⟩ := raw_list Z hw hc hb hk hT hz hqw ⟨y,hy⟩
  obtain ⟨L,hL⟩ := condition_list Z hw hm hR (raw_has_empty Z hy nyz hR) j
  exact ⟨L,q,j,hq,hj,b,T,z,R,hb,hT,hz,hR,hL⟩

theorem unary_match_iff {U T E X : M} (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (ht : MapTo t X c) (hz : EmptySet z) (hb : Binary b)
    (hk : k ∈ₘ w) (hT : PowerOf T k b) (hf : MapTo f T q) (he : Unary E f z c) :
    NonmeagerTest z t u E x U c w ↔ ∃ p, Get f p z ∧ Usable t x U p c w := by
  obtain ⟨v,hv⟩ := Z.test_section z t u E x U
  rw [NonmeagerTest.read Z hv]
  constructor
  · intro hn
    obtain ⟨a,ha,good⟩ := Growth.avoid_bad_bins Z hw ad hc t x U
    have witness : ∃ y, y ∈ₘ v ∧ ¬ y ∈ₘ a := by
      by_contra h
      exact hn (ha.down (fun y hy => Classical.byContradiction fun he' => h ⟨y,hy,he'⟩))
    obtain ⟨y,hy,hya⟩ := witness
    obtain ⟨hyU,r,hr,h⟩ := (hv y).mp hy
    rcases h with ⟨_,hre⟩|⟨h,_⟩
    · obtain ⟨_,p,hp,hpr⟩ := (he r).mp hre
      have word : Word p w := ⟨b,k,hb,hk,(hT p).mp (hf.1.domain hp)⟩
      exact ⟨p,hp,good y r hyU hya hr p word hpr⟩
    · exact (h hz).elim
  · rintro ⟨p,hp,r,hr,hn⟩ hq
    apply hn
    apply hq.down
    intro y hy
    obtain ⟨hU',a,hya,hpa⟩ := (hr y).mp hy
    exact (hv y).mpr ⟨hU',a,hya,.inl ⟨hz,(he a).mpr ⟨hya.range ht,p,hp,hpa⟩⟩⟩

#check unary_plan
#check unary_match_iff
#print axioms unary_plan
#print axioms unary_match_iff
end DMeasure
end IU.SmallTests
