import IU892MCategory
import IU892DMeasureBudget

/-! At a fixed budget a point has a neighborhood with no other
singleton above the budget. The neighborhood comes from one level
of the internal clopen exhaustion of the punctured space. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c s x d mu : M}

theorem singleton_closed (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hx : x ∈ₘ c) (hs : Singleton s x) : Closed s c w := by
  obtain ⟨b,hb,hc⟩ := hc
  obtain ⟨a,ha⟩ := Z.diff c s
  refine ⟨fun y hy => ((hs y).mp hy).symm ▸ hx,a,ha,fun y hy => ((ha y).mp hy).1,?_⟩
  intro y hy
  obtain ⟨hyc,hys⟩ := (ha y).mp hy
  have hy' := (hc y).mp hyc
  have hx' := (hc x).mp hx
  by_contra hn
  apply hys
  apply (hs y).mpr
  apply Z.mapExt hy'.1 hx'.1
  intro i hi u v hu hv
  obtain ⟨j,hj⟩ := Z.succ i
  have hjw := hw.1.2 _ _ hi hj
  obtain ⟨t,ht,hty⟩ := BM.restrict_script Z hy' (hw.closed Z hjw)
  have htx : Sub t x := by
    by_contra h
    apply hn
    refine ⟨t,⟨b,j,hb,hjw,ht⟩,hty,fun z hz htz => (ha z).mpr ⟨hz,fun hzs => ?_⟩⟩
    exact h ((hs z).mp hzs ▸ htz)
  obtain ⟨k,hk⟩ := ht.total ((hj i).mpr (.inr rfl))
  exact (hy'.single hu (BM.sub_read hty hk)).trans (hx'.single (BM.sub_read htx hk) hv)

theorem isolate (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (hx : x ∈ₘ c) (hd : d ∈ₘ w) :
    ∃ s, Word s w ∧ Sub s x ∧ ∀ y t, y ∈ₘ c → Sub s y → Singleton t y →
      ¬ Budget mu t d → y = x := by
  obtain ⟨p,hp⟩ := Z.sing x
  obtain ⟨_,a,ha,hop⟩ := singleton_closed Z hw hc hx hp
  obtain ⟨n,u,e,hn,hcore,hua,_,_,he,hbe,hbudget⟩ := open_inner_budget Z hw hc hm hop hd
  obtain ⟨b,hb,hpow⟩ := id hc
  obtain ⟨s,hs,hsx⟩ := BM.restrict_script Z ((hpow x).mp hx) (hw.closed Z hn)
  refine ⟨s,⟨b,n,hb,hn,hs⟩,hsx,fun y t hy hsy ht hbig => ?_⟩
  by_contra hne
  have hya := (ha y).mpr ⟨hy,fun h => hne ((hp y).mp h)⟩
  have hye : y ∈ₘ e := by
    refine (he y).mpr ⟨hya,fun hyu => ?_⟩
    have hxu := (hcore.level Z hpow).2 s hs y x hyu hx hsy hsx
    exact ((ha x).mp (hua _ hxu)).2 ((hp x).mpr rfl)
  have hte : Sub t e := fun z hz => ((ht z).mp hz).symm ▸ hye
  have hbt := closed_borel Z hw hc (singleton_closed Z hw hc hy ht)
  exact hbig (fun o ho h => hbudget o ho (hm.mono Z hw hbt hbe hte h))

#check singleton_closed
#check isolate
#print axioms singleton_closed
#print axioms isolate
end DMeasure
end IU.SmallTests
