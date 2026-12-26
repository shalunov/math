import IU892OrderedMeets
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure IU.SmallTests.Paste
universe u
variable {X : Type u} [L.Structure X] {w mu c k d f a b l t : X}
variable (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w) (hm : Probability mu c w)

theorem outer_sub (ha : OuterNull mu a c w) (s : Sub b a) : OuterNull mu b c w := by
  refine ⟨BM.sub_trans s ha.1,fun i iw ip => ?_⟩
  obtain ⟨u,o,h,r,h1,q⟩ := ha.2 i iw ip
  exact ⟨u,o,h,BM.sub_trans s r,h1,q⟩

include Z hw ad hc hm in
theorem inner_null_test (ha : Sub a c)
    (no : ∀ p, Closed p c w → Sub p a → NullBorel mu p c w) : OuterNull mu a c w := by
  obtain ⟨l,dl⟩ := Z.diff c a
  obtain ⟨b,_,g,_,hg,_,cl,_,hu,_,_,_,bl,_,mx,_⟩ := coded_envelopes Z hw ad hc
    (A:=l) (fun _ h => ((dl _).mp h).1) hm
  obtain ⟨t,dt⟩ := Z.diff c b
  have gt : GD t c w := open_gap Z hw hg hg hu hu
    (fun _ _ h => (cl _ _ h).1) (fun _ _ h => (cl _ _ h).1) dt
    (fun x => ⟨fun q => ⟨q,((dt _).mp q).2⟩,And.left⟩)
  have nt : NullBorel mu t c w := by
    by_contra n
    obtain ⟨F,hF,o,meet⟩ := gt
    obtain ⟨k,ck,kt,pk⟩ := positive_closed_inside Z hw hc hm hF o meet n
    obtain ⟨v,cv,vk,side,pv⟩ := closed_two_sides Z hw ad hc hm ck pk a
    rcases side with sub|dis
    · exact pv (no _ cv sub)
    exact pv (increment_null Z hw hc hm hg hu cl mx cv
      (fun x h => (dl x).mpr ⟨cv.1 x h,dis x h⟩)
      (fun x xb xv => ((dt x).mp (kt x (vk x xv))).2 xb))
  exact outer_sub ((nt.1.outerNull_iff Z hw hm).mpr nt)
    (fun x h => (dt _).mpr ⟨ha x h,fun e => ((dl x).mp (bl x e)).2 h⟩)

include Z hw ad hc hm in
theorem probe_exhausts {J : X} (hJ : ListsPairs J w) (ha : Sub a c)
    (hf : Graph f w) (p : ∀ i u, Get f i u → Closed u c w ∧ InnerProbe J a mu c w i u)
    (l' : SeqUnion l f w) (dt : DiffSet t a l) :
    BorelSet l c w ∧ Sub l a ∧ OuterNull mu t c w := by
  obtain ⟨b,hb,bb,ba,hit⟩ := lower_extremum Z hw hc hm hJ hf p
  obtain rfl := Z.ext fun x => (hb x).trans (l' x).symm
  refine ⟨bb,ba,inner_null_test Z hw ad hc hm (fun x h => ha x ((dt x).mp h).1) ?_⟩
  intro v cv vt
  have each (k u : X) (h : Get f k u) : Closed u c w ∧ Sub u a := by
    obtain ⟨cl,_,_,_,s,_⟩ := p _ _ h
    exact ⟨cl,s⟩
  exact increment_null Z hw hc hm hf l' each hit cv
    (fun x h => ((dt x).mp (vt x h)).1) (fun x xl xv => ((dt x).mp (vt x xv)).2 xl)

#print axioms probe_exhausts
end IU892Transfer
