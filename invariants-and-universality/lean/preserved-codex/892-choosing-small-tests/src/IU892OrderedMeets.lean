import IU892SimultaneousNull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure IU.SmallTests.CategoryPrefix
universe u
variable {X : Type u} [L.Structure X] {w mu c F P n m q : X}
variable (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
include Z hw ad hc

theorem simultaneous_hulls (hm : Probability mu c w)
    (hF : Graph F w) (sm : ∀ i a, Get F i a → OuterNull mu a c w) :
    ∃ R e, Graph R w ∧ SeqUnion e R w ∧ NullBorel mu e c w ∧
      ∀ i a t, Get F i a → Get R i t → NullBorel mu t c w ∧ Sub a t := by
  obtain ⟨J,hJ,inj⟩ := Grouped.bijection Z hw
  obtain ⟨G,hG,g⟩ := explicit_open_covers Z hw ad hc hm hF sm hJ
  obtain ⟨R,hR,r⟩ := cover_bank Z J G c w
  obtain ⟨e,he⟩ := Z.collect hR
  have cover (i a t : X) (h : Get F i a) (u : Get R i t) : NullBorel mu t c w ∧ Sub a t := by
    refine ⟨cover_null Z hw hc hm hJ inj (hF.domain h) hG ?_ (r _ _ u),?_⟩
    · intro n d b j k
      obtain ⟨o,_,y⟩ := g _ _ _ _ _ j h k
      exact ⟨o,y⟩
    intro x xa
    exact (r _ _ u x).mpr ⟨(sm i a h).1 x xa,fun n d b j k => (g n i d a b j h k).2.1 _ xa⟩
  refine ⟨R,e,hR,he,null_sequence Z hw hm hR ?_ he,cover⟩
  intro i t u
  obtain ⟨a,h⟩ := hF.2.1 i (hR.domain u)
  exact (cover i a t h u).1

theorem closes_tag (tag : EmptySet q ∨ Probability q c w) : Closes q c w := by
  by_cases z : EmptySet q
  · exact closes_empty Z hw ad hc z
  have hm := tag.resolve_left z
  intro F hF sm
  obtain ⟨R,e,hR,he,ne,cover⟩ := simultaneous_hulls Z hw ad hc hm hF
    (fun i a h => ((sm i a h).resolve_left (fun u => z u.1)).2)
  refine ⟨e,.inr ⟨z,(ne.1.outerNull_iff Z hw hm).mpr ne⟩,fun i a g x xa => ?_⟩
  obtain ⟨b,h⟩ := hR.2.1 i (hF.domain g)
  exact (he x).mpr ⟨i,b,hF.domain g,h,(cover _ _ _ g h).2 _ xa⟩

theorem ordered_meets (hP : Prefix P n c w) : Meets P n c w :=
  initial_meet Z hw hP.2.1 (fun i q e => closes_tag Z hw ad hc (hP.2.2 i q e))
    hP.1 (BM.sub_refl n)

theorem ordered_before (hP : Prefix P m c w) (s : Succ m n) : Meets P n c w :=
  initial_meet Z hw hP.2.1 (fun i q e => closes_tag Z hw ad hc (hP.2.2 i q e))
    (hw.closed Z hP.1 n (BM.succ_hit s)) (BM.succ_le s)

theorem mixed_category_step (hP : Prefix P m c w) (s : Succ m n)
    (e : Get P n q) (z : EmptySet q) (prev : SelectAt P n c w) :
    SelectAt P m c w := by
  intro A hA ht
  obtain ⟨g,h,T,_,f,l,done⟩ := category_grouped Z hw ad hc hP s e z prev hA ht
  exact ⟨g,h,done (ordered_before Z hw ad hc hP s T f l)⟩

#check ordered_meets
#check mixed_category_step
#print axioms simultaneous_hulls
#print axioms ordered_meets
#print axioms mixed_category_step
end IU892Transfer
