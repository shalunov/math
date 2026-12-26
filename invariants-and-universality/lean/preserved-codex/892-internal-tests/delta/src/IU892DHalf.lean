import IU892DRate
import IU892DMatch

/-! A fixed rational rate below half the retained budget.
The off marker exists even when a test is empty. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


theorem below_half (Z : ZF M) (hw : Omega w) (hj : j ∈ₘ w) :
    ∃ r, r ∈ₘ w ∧ BelowHalf r j := by
  obtain ⟨z,hz⟩ := Z.empty
  obtain ⟨o,ho⟩ := Z.succ z
  obtain ⟨t,ht⟩ := Z.succ o
  have hb : Binary t := ⟨z,o,hz,ho,ht⟩
  have hp : Positive o := ⟨z,BM.succ_hit ho⟩
  obtain ⟨q,hq,hqp,a,b,ha,hb',hle⟩ := rat_two_below Z hw hb hj hp
  obtain ⟨r,hr⟩ := Z.succ q
  obtain ⟨v,hv⟩ := Z.product o r
  have sub : Sub b v := by
    intro x hx
    obtain ⟨i,l,hi,hl,hop⟩ := (hb' x).mp hx
    exact hv.get hi (BM.succ_le hr _ hl) hop
  obtain ⟨g,hg,he⟩ := Z.makeMap b v (fun e => e sndV = e fstV) (by apply D.eq)
    (fun x hx => ⟨x,⟨sub _ hx,rfl⟩,fun _ h => h.2⟩)
  change ∀ x y, Get g x y → y = x at he
  have inj : InjectiveOn g := fun _ _ _ h k => (he _ _ h).symm.trans (he _ _ k)
  exact ⟨r,hw.1.2 _ _ hq hr,⟨t,o,hb,⟨z,hz,ho⟩,a,v,ha,hv,
    hle.target_injection Z hg inj⟩,q,BM.succ_hit hr,hqp⟩

theorem rate_exists (Z : ZF M) (hw : Omega w) (hd : d ∈ₘ w) : ∃ q, Rate q d w := by
  obtain ⟨j,hj⟩ := Z.succ d
  obtain ⟨r,hr,h⟩ := below_half Z hw (hw.1.2 _ _ hd hj)
  obtain ⟨s,hs⟩ := Z.cut w (fun e => BelowHalf (e arg) (e (param j))) (by apply D.BelowHalf)
  change ∀ x, x ∈ₘ s ↔ x ∈ₘ w ∧ BelowHalf x j at hs
  obtain ⟨q,hq,hmin⟩ := Z.foundation s ⟨r,(hs _).mpr ⟨hr,h⟩⟩
  obtain ⟨hqw,hq'⟩ := (hs q).mp hq
  exact ⟨q,hqw,j,hj,hq',fun v hv ht => hmin v hv ((hs _).mpr ⟨hw.closed Z hqw _ hv,ht⟩)⟩

theorem rate_eq (Z : ZF M) (hw : Omega w) (hq : Rate q d w) (hr : Rate r d w) : q = r := by
  obtain ⟨hqw,j,hj,hq,h⟩ := hq
  obtain ⟨hrw,l,hl,hr,h'⟩ := hr
  have e := BM.succ_eq Z hl hj
  subst l
  rcases hw.trichotomy Z hqw hrw with e|e|e
  · exact (h' q e hq).elim
  · exact e
  · exact (h r e hr).elim

#check rate_exists
#print axioms rate_exists
#print axioms rate_eq
end DMeasure
end IU.SmallTests
