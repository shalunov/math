import IU892DPointMasses
import IU892DThin
import IU892DWordCard

/-! A single fixed set of point masses, the original ordered
prefix, and a finite palette of colors of strictly smaller mass
than the specified positive reciprocal budget. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


variable {H P : M}

def Cheaper (mu v d w : M) : Prop :=
  ∃ o j, One o ∧ RatCode o j w ∧ RatLess o j o d ∧ ¬ PositiveAt mu v o j

theorem cheaper (Z : ZF M) (hw : Omega w) (hd : d ∈ₘ w) (hj : Succ j d)
    (h : Budget mu v j) : Cheaper mu v d w := by
  obtain ⟨o,ho,how⟩ := Z.one hw
  obtain ⟨z,hz⟩ := Z.empty
  have hp : Positive o := ⟨z,(ho.single hz Z z).mpr rfl⟩
  exact ⟨o,j,ho,⟨how,hw.1.2 _ _ hd hj,d,BM.succ_hit hj⟩,
    rat_unit_lt Z ho hj hp,h o ho⟩

theorem palette_unique (Z : ZF M) (hw : Omega w) (hc : PowerOf c w b)
    (hn : n ∈ₘ w) (hH : PowerOf H n b) (hy : y ∈ₘ c) :
    ∃! s, s ∈ₘ H ∧ Sub s y := by
  have hym := (hc y).mp hy
  obtain ⟨s,hs,hsy⟩ := BM.restrict_script Z hym (hw.closed Z hn)
  refine ⟨s,⟨(hH s).mpr hs,hsy⟩,?_⟩
  rintro t ⟨ht,hty⟩
  have ht' := (hH t).mp ht
  have hts := prefixes_sub Z ht'.1 hs.1 hym.1.2.2 hty hsy (BM.sub_refl _)
  have hst := prefixes_sub Z hs.1 ht'.1 hym.1.2.2 hsy hty (BM.sub_refl _)
  exact Z.ext fun x => ⟨hts x,hst x⟩

theorem palette_finite (Z : ZF M) (hw : Omega w) (hb : Binary b)
    (hn : n ∈ₘ w) (hH : PowerOf H n b) : ∃ k, k ∈ₘ w ∧ Positive k ∧ CardAs k H := by
  obtain ⟨k,hk,hcard⟩ := word_card Z hw hb hn hH
  refine ⟨k,hk,?_,hcard⟩
  obtain ⟨z,o,_,_,ho⟩ := hb
  obtain ⟨s,hs,_⟩ := Z.makeMap n b (fun e => e sndV = e (par o)) (by apply D.eq)
    (fun _ _ => ⟨o,⟨(ho _).mpr (.inr rfl),rfl⟩,fun _ h => h.2⟩)
  obtain ⟨f,hf,_,hon⟩ := hcard
  obtain ⟨i,hi⟩ := hon s ((hH s).mpr hs)
  exact ⟨i,hf.1.domain hi⟩

theorem finite_palette (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : BorelSet a c w)
    (ht : ∀ x s, x ∈ₘ a → Singleton s x → NullBorel mu s c w) (hd : d ∈ₘ w) :
    ∃ b n H k j, Binary b ∧ n ∈ₘ w ∧ PowerOf H n b ∧ k ∈ₘ w ∧ Positive k ∧ CardAs k H ∧
      Succ j d ∧ (∀ y, y ∈ₘ a → ∃! s, s ∈ₘ H ∧ Sub s y) ∧
      ∀ s, s ∈ₘ H → ∃ v, Cylinder v s a ∧ BorelSet v c w ∧ Budget mu v j ∧ Cheaper mu v d w := by
  obtain ⟨j,hj⟩ := Z.succ d
  obtain ⟨n,hn,hthin⟩ := thin_bins Z hw hc hm ha ht (hw.1.2 _ _ hd hj)
  obtain ⟨b,hb,hc⟩ := hc
  obtain ⟨H,hH⟩ := Z.maps n b
  obtain ⟨k,hk,hp,hcard⟩ := palette_finite Z hw hb hn hH
  refine ⟨b,n,H,k,j,hb,hn,hH,hk,hp,hcard,hj,
    fun y hy => palette_unique Z hw hc hn hH (ha.1 _ hy),?_⟩
  intro s hs
  obtain ⟨v,hv⟩ := Z.cylinder a s
  have hh := (hH s).mp hs
  have hsw : Word s w := ⟨b,n,hb,hn,hh⟩
  have he := hthin s v hsw hh.1 hv
  exact ⟨v,hv,hv.borel Z ha hsw,he,cheaper Z hw hd hj he⟩

#check finite_palette
#print axioms finite_palette
end DMeasure
end IU.SmallTests
