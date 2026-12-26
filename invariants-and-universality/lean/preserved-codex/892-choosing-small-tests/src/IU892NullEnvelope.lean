import IU892Completed
import IU892DMeasureLimits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w mu c k d f a b l : X}
variable (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w) (hm : Probability mu c w)
include Z hw ad hc hm

theorem closed_two_sides (ck : Closed k c w) (pos : ¬ NullBorel mu k c w) (a : X) :
    ∃ v, Closed v c w ∧ Sub v k ∧ (Sub v a ∨ DisjointIn v a) ∧ ¬ NullBorel mu v c w := by
  by_cases atom : NoPointMass mu k c w
  · exact positive_monochromatic Z hw ad hc hm ck pos atom
      (fun _ i => thin_bins Z hw hc hm (closed_borel Z hw hc ck) atom i) a
  by_contra none
  apply atom
  intro x s xk eq
  by_contra n
  refine none ⟨s,singleton_closed Z hw hc (ck.1 x xk) eq,
    fun y sy => ((eq y).mp sy).symm ▸ xk,?_,n⟩
  by_cases xa : x ∈ₘ a
  · exact .inl (fun y sy => ((eq y).mp sy).symm ▸ xa)
  exact .inr fun y sy ya => xa (((eq y).mp sy) ▸ ya)

theorem null_complement_exhaustion (ha : OuterNull mu a c w) :
    ∃ f b t, Graph f w ∧ Increasing f ∧ SeqUnion b f w ∧ DiffSet t c b ∧
      NullBorel mu t c w ∧ Sub a t ∧ ∀ i u, Get f i u → Closed u c w := by
  obtain ⟨p,np,ap⟩ := (completed_outerNull_iff_hull Z hw hm).mp
    ⟨arbitrary_completed Z hw ad hc hm ha.1,ha⟩
  obtain ⟨l,dl⟩ := Z.diff c p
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
    obtain ⟨v,cv,vk,side,pv⟩ := closed_two_sides Z hw ad hc hm ck pk p
    rcases side with sub|dis
    · exact pv (null_sub Z hw hm (closed_borel Z hw hc cv) np sub)
    exact pv (increment_null Z hw hc hm hg hu cl mx cv
      (fun x h => (dl x).mpr ⟨cv.1 x h,dis x h⟩)
      (fun x xb xv => ((dt x).mp (kt x (vk x xv))).2 xb))
  obtain ⟨z,z0⟩ := Z.empty
  have j : JoinSet b b z := fun x =>
    ⟨Or.inl,fun h => h.resolve_right (z0 x)⟩
  obtain ⟨f,hf,inc,hU,step⟩ := closed_stages Z hw hc hg hu cl
    (empty_closed_null Z hw hc hm z0).1 (fun x h => (z0 x h).elim) j
  exact ⟨f,b,t,hf,inc,hU,dt,nt,fun x h => (dt _).mpr ⟨ha.1 x h,fun e =>
    ((dl x).mp (bl x e)).2 (ap x h)⟩,fun _ _ h => (step _ _ h).2.1⟩

theorem null_open_budget (ha : OuterNull mu a c w) (dw : d ∈ₘ w) :
    ∃ o, OpenIn o c w ∧ Sub a o ∧ Budget mu o d := by
  obtain ⟨f,b,t,hf,inc,hb,dt,nt,at',cl⟩ := null_complement_exhaustion Z hw ad hc hm ha
  obtain ⟨i,v,e,g,vb,de,be,bud⟩ := exhaustion_budget Z hw hm hf
    (fun _ _ u => closed_borel Z hw hc (cl _ _ u)) inc hb dw
  obtain ⟨_,o,r,op⟩ := cl _ _ g
  have eo : Sub e o := fun x h => (r x).mpr ⟨be.1 x h,((de x).mp h).2⟩
  have gap : DiffSet t o e := by
    intro x
    rw [dt x,r x,de x]
    exact ⟨fun h => ⟨⟨h.1,fun m => h.2 (vb _ m)⟩,fun m => h.2 m.1⟩,
      fun h => ⟨h.1.1,fun m => h.2 ⟨m,h.1.2⟩⟩⟩
  obtain ⟨z,hz,zo⟩ := matching_of_null_gap Z hw hm be (open_borel Z hw hc op) eo gap nt
  refine ⟨o,op,fun x h => ((gap x).mp (at' x h)).1,?_⟩
  rintro i hi ⟨v,ov,p⟩
  obtain ⟨_,_,G,_⟩ := hm
  exact bud i hi ⟨z,hz,G.2.2 _ _ _ ov zo ▸ p⟩

#print axioms null_open_budget
end IU892Transfer
