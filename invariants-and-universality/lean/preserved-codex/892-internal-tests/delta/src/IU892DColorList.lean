import IU892DLabelPred
import IU892DRectangle
import IU892DPowerCard

/-! At one fixed depth, take all functions from the set of bins to
the chosen palette, with the uniform list indexed by their actual finite cardinal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


variable {T H N R J : M}

theorem test_sub (hp : ProductOf r c c) (h : BorelRelation N c w) : Sub N r := by
  obtain ⟨p,hp',hs,_⟩ := h
  intro x hx
  exact (hp x).mpr ((hp' x).mp (hs x hx))

theorem test_unique (Z : ZF M) (h : ColorTest N F a c mu d j w)
    (h' : ColorTest R F a c mu d j w) : N = R := by
  obtain ⟨p,hp⟩ := Z.product c c
  apply Z.ext
  intro t
  by_cases ht : t ∈ₘ p
  · obtain ⟨x,y,_,_,ho⟩ := (hp t).mp ht
    exact (ho.read Z N).symm.trans ((h.2.1 x y).trans ((h'.2.1 x y).symm.trans (ho.read Z R)))
  · exact iff_of_false (fun e => ht (test_sub hp h.1 t e)) (fun e => ht (test_sub hp h'.1 t e))

theorem color_list (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hb : Binary b) (hk : k ∈ₘ w) (hn : n ∈ₘ w) (hT : PowerOf T k b) (hH : PowerOf H n b)
    (ha : BorelSet a c w) (hd : d ∈ₘ w) (hj : Succ j d)
    (hbudget : ∀ s v, s ∈ₘ H → Cylinder v s a → Budget mu v j) :
    ∃ L, ColorList L T H a c mu d j w := by
  obtain ⟨F,hF⟩ := Z.maps T H
  obtain ⟨t,ht,htc⟩ := word_card Z hw hb hk hT
  obtain ⟨h,hh,hhp,hhc⟩ := palette_finite Z hw hb hn hH
  obtain ⟨m,hm,hmp,g,hg,hgi,hgo⟩ := power_card Z hw ht htc hh hhp hhc hF
  obtain ⟨p,hp⟩ := Z.product c c
  obtain ⟨s,hs⟩ := Z.power p
  obtain ⟨L,hL,he⟩ := Z.makeMap m s (fun e => ∃ f, Get (e (par g)) (e fstV) f ∧
      ColorTest (e sndV) f (e (par a)) (e (par c)) (e (par mu)) (e (par d))
        (e (par j)) (e (par w))) (by apply D.ex; apply D.conj; apply D.Get; apply D.ColorTest) (by
      intro i hi
      obtain ⟨f,hf⟩ := hg.total hi
      obtain ⟨N,hN,read,bud⟩ := labeled_rectangle Z hw hc hb hk hn hT hH ha
        ((hF f).mp (hg.range hf)) hbudget
      have test : ColorTest N f a c mu d j w :=
        ⟨hN,read,fun x v hx hv => ⟨bud x v hx hv,cheaper Z hw hd hj (bud x v hx hv)⟩⟩
      refine ⟨N,⟨(hs _).mpr (test_sub hp hN),f,hf,test⟩,?_⟩
      rintro R ⟨_,f',hf',test'⟩
      have eq := hg.single hf' hf
      subst f'
      exact test_unique Z test' test)
  change ∀ i N, Get L i N → ∃ f, Get g i f ∧ ColorTest N f a c mu d j w at he
  refine ⟨L,F,m,g,hF,hm,hmp,hL.1,hg,hgi,hgo,?_⟩
  intro i f N hf hN
  obtain ⟨f',hf',test⟩ := he _ _ hN
  exact hg.single hf' hf ▸ test

#check color_list
#print axioms color_list
end DMeasure
end IU.SmallTests
