import IU892DScripts

/-! The least available internal move at each finite history determines a
branch. Formula induction and Separation apply at every model natural. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace BM
variable {w c r f g h q i j k m n x y z a b s t U W : M}

theorem minimal_agree (Z : ZF M) (hw : Omega w) (hf : MapTo f w w) (hg : MapTo g w w)
    (hm : m ∈ₘ w) (hn : n ∈ₘ w) (a : MinimalScript q f m w) (b : MinimalScript q g n w)
    (hq : ∀ l u, l ∈ₘ w → MapTo u w w → Get q l u →
      ∀ j, j ∈ₘ l → ∀ k, Succ k j → Get q k u)
    (him : i ∈ₘ m) (hin : i ∈ₘ n) : SameAt f g i := by
  by_contra he
  obtain ⟨s,hs⟩ := Z.cut m (fun e => e arg ∈ₘ e (param n) ∧
    ¬ SameAt (e (param f)) (e (param g)) (e arg))
    (by apply D.conj; apply D.atom; apply D.neg; apply D.SameAt)
  change ∀ j, j ∈ₘ s ↔ j ∈ₘ m ∧ j ∈ₘ n ∧ ¬ SameAt f g j at hs
  obtain ⟨j,hj,hmin⟩ := Z.foundation s ⟨i,(hs i).mpr ⟨him,hin,he⟩⟩
  obtain ⟨hjm,hjn,hne⟩ := (hs j).mp hj
  have ag : AgreeBefore f g j := by
    intro r hr
    by_contra bad
    exact hmin r hr ((hs r).mpr ⟨hw.transitive Z hm j hjm r hr,
      hw.transitive Z hn j hjn r hr,bad⟩)
  obtain ⟨k,hk⟩ := Z.succ j
  apply hne
  intro x y hx hy
  rcases hw.trichotomy Z (hf.range hx) (hg.range hy) with e | e | e
  · exact (b.2 j k f hjn hk hf (hq m f hm hf a.1 j hjm k hk) (ag_symm ag) ⟨x,y,hx,hy,e⟩).elim
  · exact e
  · exact (a.2 j k g hjm hk hg (hq n g hn hg b.1 j hjn k hk) ag ⟨y,x,hy,hx,e⟩).elim

theorem minimal_successor (Z : ZF M) (hw : Omega w) (hf : MapTo f w w) (hi : i ∈ₘ w)
    (hj : Succ j i) (h : MinimalScript q f i w)
    (hstep : ∃ g, MapTo g w w ∧ Get q j g ∧ AgreeBefore f g i) :
    ∃ g, MapTo g w w ∧ MinimalScript q g j w := by
  obtain ⟨s,hs⟩ := Z.cut w (fun e => ∃ g, MapTo g (e (param w)) (e (param w)) ∧
    Get (e (param q)) (e (param j)) g ∧ AgreeBefore (e (param f)) g (e (param i)) ∧
    Get g (e (param i)) (e arg))
    (by apply D.ex; apply D.conj; apply D.MapTo; apply D.conj; apply D.Get
        apply D.conj; apply D.AgreeBefore; apply D.Get)
  change ∀ k, k ∈ₘ s ↔ k ∈ₘ w ∧ ∃ g, MapTo g w w ∧ Get q j g ∧
    AgreeBefore f g i ∧ Get g i k at hs
  obtain ⟨g,hg,hq,he⟩ := hstep
  obtain ⟨v,hv⟩ := hg.total hi
  obtain ⟨a,ha,hmin⟩ := Z.foundation s ⟨v,(hs v).mpr ⟨hg.range hv,g,hg,hq,he,hv⟩⟩
  obtain ⟨_,u,hu,huq,ag,hua⟩ := (hs a).mp ha
  refine ⟨u,hu,huq,?_⟩
  intro k l t hk hl ht hqt hag bad
  obtain ⟨b,c,hb,hc,hbc⟩ := bad
  rcases (hj k).mp hk with hki | rfl
  · have hkw := hw.closed Z hi k hki
    obtain ⟨d,hd⟩ := hf.total hkw
    have e := ag k hki d c hd hc
    subst d
    exact h.2 k l t hki hl ht hqt
      (ag_trans Z hw hu hkw (ag_le ag (hw.transitive Z hi k hki)) hag) ⟨b,c,hb,hd,hbc⟩
  · have e := succ_eq Z hl hj
    subst l
    have e' := hu.single hc hua
    subst c
    exact hmin b hbc ((hs b).mpr
      ⟨ht.range hb,t,ht,hqt,ag_trans Z hw hu hi ag hag,hb⟩)

theorem branch (Z : ZF M) (hw : Omega w) (q : M)
    (hz : ∀ i, EmptySet i → ∃ f, MapTo f w w ∧ Get q i f)
    (hs : ∀ i j f, i ∈ₘ w → Succ j i → MapTo f w w → Get q i f →
      ∃ g, MapTo g w w ∧ Get q j g ∧ AgreeBefore f g i)
    (hq : ∀ l u, l ∈ₘ w → MapTo u w w → Get q l u →
      ∀ j, j ∈ₘ l → ∀ k, Succ k j → Get q k u)
    (hc : ∀ i f g, i ∈ₘ w → MapTo f w w → MapTo g w w →
      Get q i f → AgreeBefore f g i → Get q i g) :
    ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → Get q i f := by
  have has (i : M) (hi : i ∈ₘ w) : ∃ f, MapTo f w w ∧ MinimalScript q f i w := by
    refine hw.induct Z (fun e => ∃ u, MapTo u (e (param w)) (e (param w)) ∧
      MinimalScript (e (param q)) u (e arg) (e (param w))) ?_ ?_ ?_ i hi
    · apply D.ex; apply D.conj; apply D.MapTo; apply D.MinimalScript
    · intro z he
      obtain ⟨f,hf,h⟩ := hz z he
      exact ⟨f,hf,h,fun j _ _ hj => (he j hj).elim⟩
    · rintro m n hm hn ⟨f,hf,h⟩
      exact minimal_successor Z hw hf hm hn h (hs m n f hm hn hf h.1)
  obtain ⟨f,hf,he⟩ := Z.makeMap w w
    (fun e => AtScript (e (par q)) (e (par w)) (e fstV) (e sndV))
    (by apply D.AtScript) (by
      intro i hi
      obtain ⟨j,hj⟩ := Z.succ i
      have hjw := hw.1.2 i j hi hj
      obtain ⟨g,hg,h⟩ := has j hjw
      obtain ⟨a,ha⟩ := hg.total hi
      refine ⟨a,⟨hg.range ha,j,g,hj,hg,h,ha⟩,?_⟩
      rintro b ⟨_,k,t,hk,ht,hm,hb⟩
      have e : k = j := succ_eq Z hk hj
      subst k
      exact minimal_agree Z hw ht hg hjw hjw hm h hq (succ_hit hj) (succ_hit hj) b a hb ha)
  change ∀ i a, Get f i a → AtScript q w i a at he
  refine ⟨f,hf,fun i hi => ?_⟩
  obtain ⟨g,hg,h⟩ := has i hi
  refine hc i g f hi hg hf h.1 ?_
  intro j hj a b ha hb
  obtain ⟨k,u,hk,hu,hm,hb'⟩ := he j b hb
  have hkw := hw.1.2 j k (hw.closed Z hi _ hj) hk
  exact minimal_agree Z hw hg hu hi hkw h hm hq hj (succ_hit hk) a b ha hb'

#check branch
#print axioms branch
end BM
end IU.SmallTests
