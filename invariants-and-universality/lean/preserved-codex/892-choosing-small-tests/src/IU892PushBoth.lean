import IU892PartialInverse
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

open IU823FO (leP leQ ll ltS Sle nlt split_lt total refl next trans tll llt)
variable {o r p q l E D₀ ν κ : X}

include Z hw hm in
theorem cap_full (full : FullOn mu a c w) (ht : BorelSet t c w)
    (u : Cap v t a) (l : X) : Get mu t l ↔ Get mu v l := by
  obtain ⟨x,e⟩ := Z.diff t v
  obtain ⟨y,p⟩ := Z.diff c a
  have bv := u.borel Z ht full.1
  have n : NullBorel mu x c w := by
    refine null_sub Z hw hm (ht.relative_diff Z bv e) (full.2 _ p) ?_
    intro x d
    obtain ⟨xt,xv⟩ := (e _).mp d
    exact (p _).mpr ⟨ht.1 _ xt,fun r => xv ((u _).mpr ⟨xt,r⟩)⟩
  obtain ⟨_,b,g⟩ := matching_of_null_gap Z hw hm bv ht (fun _ h => ((u _).mp h).1) e n
  obtain ⟨_,_,f,_⟩ := hm
  exact ⟨fun m => f.2.2 _ _ _ g m ▸ b,fun m => f.2.2 _ _ _ b m ▸ g⟩

include Z hw hm in
theorem push_restrict (hd : BorelSet d c w) (hf : MapTo f d c) (words : ReadsWords f c w)
    (push : Push mu ν f c w) (full : FullOn mu a c w)
    (graph : ∀ x y, Get h x y ↔ x ∈ₘ a ∧ Get f x y) :
    Push mu ν h c w := by
  refine ⟨push.1,?_⟩
  intro s v bs u l
  obtain ⟨t,p⟩ := pre_exists Z hf.1 s
  refine (push.2 s t bs p l).trans (cap_full Z hw hm full (pull_borel Z hf hd words bs p) ?_ l)
  intro x
  rw [u x,p x]
  constructor
  · rintro ⟨y,e,m⟩
    exact ⟨⟨y,((graph _ _).mp e).2,m⟩,((graph _ _).mp e).1⟩
  rintro ⟨⟨y,e,m⟩,xa⟩
  exact ⟨y,(graph _ _).mpr ⟨xa,e⟩,m⟩

include Z hw hm in
theorem push_back (full : FullOn mu a c w) (bb : BorelSet b c w)
    (inv : InversePair h g a b c w) (p : Push mu ν h c w) :
    FullOn ν b c w ∧ Push ν mu g c w := by
  constructor
  · refine ⟨bb,?_⟩
    intro t d
    obtain ⟨z,hz⟩ := Z.empty
    have pre : Pre h t z := by
      intro x
      refine iff_of_false (hz _) ?_
      rintro ⟨y,e,yt⟩
      exact ((d y).mp yt).2 (inv.backward.1.domain ((inv.inverse _ _).mp e))
    obtain ⟨s,hs,k,_,empty,_⟩ := id hm
    obtain ⟨_,l⟩ := k.2.1 z ((hs _).mpr (pull_borel Z inv.forward full.1 inv.forwardWords (bb.diff d) pre))
    exact ⟨bb.diff d,_,(p.2 _ _ (bb.diff d) pre _).mpr l,empty _ _ hz l⟩
  refine ⟨hm,?_⟩
  intro t v bt pre r
  obtain ⟨l,u⟩ := pre_exists Z inv.forward.1 v
  refine (cap_full Z hw hm full bt (v:=l) ?_ r).trans
    (p.2 _ _ (pull_borel Z inv.backward bb inv.backwardWords bt pre) u r).symm
  intro x
  rw [u x]
  constructor
  · rintro ⟨y,e,yv⟩
    exact ⟨(pre.eval inv.backward ((inv.inverse _ _).mp e)).mp yv,inv.forward.1.domain e⟩
  rintro ⟨xt,xa⟩
  obtain ⟨y,e⟩ := inv.forward.total xa
  exact ⟨_,e,(pre.eval inv.backward ((inv.inverse _ _).mp e)).mpr xt⟩

include Z in
theorem push_null (hf : MapTo f d c) (bd : BorelSet d c w) (words : ReadsWords f c w)
    (push : Push mu ν f c w) (ba : BorelSet a c w) (pre : Pre f a b) :
    BorelSet b c w ∧ (NullBorel ν a c w ↔ NullBorel mu b c w) := by
  have bb := pull_borel Z hf bd words ba pre
  exact ⟨bb,⟨fun ⟨_,_,e,u⟩ => ⟨bb,_,(push.2 _ _ ba pre _).mp e,u⟩,
    fun ⟨_,_,e,u⟩ => ⟨ba,_,(push.2 _ _ ba pre _).mpr e,u⟩⟩⟩

#print axioms push_back
#print axioms push_null
end IU892Transfer
