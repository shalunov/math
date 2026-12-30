import SharpActualEMCrossEarlier
import SharpActualEMCrossFamily
import SharpActualEMCrossFrontSelector
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- First choose the least upper point. At this point fix only the
upper tuple, and minimize rank across all eligible lower endpoints,
lower tuples and common marked parameters. -/
structure SharpEMCrossMinimum (G : SharpEMDecoder V) (A Y W T j n s p : V.obj) : Prop where
  code : V.mem p G.C
  earlier : ∀ i l K O C E S n s t, sharpEMCutFrame V A i K O C E S →
    SharpEMFront V Y W i l n s t → V.mem l j → sharpEMCrossFront V W K G.C T n s t
  before : ∀ i K O C E S t, sharpEMCutFrame V A i K O C E S → SharpEMFront V Y W i j n s t →
    ∀ c a b, V.mem c G.C → V.mem (V.app G.K c) (V.app G.K p) →
    sharpEMCrossPair V W K n s t a b → (V.atPair T c a ↔ V.atPair T c b)

theorem SharpEMRealizationTest.cross_stage (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (cut : sharpEMCutFrame V A v W Q D F T) (hist : relativeHistory V (sharpMarkedDefBase V A) v R)
    (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S) : V.atPair R i K := by
  obtain ⟨M,old,mk⟩ := sharp_actual_em_order_last f.1.2
  have compare := sharp_marked_histories_overlap cut.1.1 f.1.1 hist old
  obtain ⟨_,_,rfl,m,_⟩ := hist
  have e := (m.2 _ ((V.mem_succ _ _).mpr (.inl (q.ord iy).2.2.1))).2
  exact compare _ _ _ e mk ▸ e

theorem SharpEMRealizationTest.cross_minimum (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (cut : sharpEMCutFrame V A v W Q D F T)
    (bad : ¬ sharpEMFrameGood V A W G.C T (fun x => V.mem x Y)) :
    ∃ j n s p i K O C E S t a b, SharpEMCrossMinimum G A Y W T j n s p ∧
      sharpEMCutFrame V A i K O C E S ∧ SharpEMFront V Y W i j n s t ∧
      sharpEMCrossPair V W K n s t a b ∧ ¬ (V.atPair T p a ↔ V.atPair T p b) := by
  obtain ⟨j,r,mn,l,n,s,u,a,b,front,ab,diff⟩ :=
    sharp_actual_em_front_min G q.facts.bound q.facts.mark q.low_ord bad
  obtain ⟨R,hist,_⟩ := sharp_actual_em_order_last cut.1.2
  obtain ⟨Z,_,_,_,_,f⟩ := sharp_actual_em_cut_at A (q.ord front.base).1
  have ex : sharpEMCrossConflict V Y W T j n s R r :=
    ⟨_,_,_,_,_,q.cross_stage cut hist front.base f,front,q.cross_pair front.base f ab,diff⟩
  obtain ⟨p,pc,⟨i,K,t,x,y,ik,next,xy,no⟩,lower⟩ := sharp_actual_em_cross_family G mn.code ex
  obtain ⟨K',_,_,_,_,g⟩ := sharp_actual_em_cut_at A (q.ord next.base).1
  have ik' := q.cross_stage cut hist next.base g
  have eq : K = K' := by
    obtain ⟨_,_,rfl,m,_⟩ := hist
    exact (map_at m ik).symm.trans (map_at m ik')
  subst K'
  refine ⟨j,n,s,p,i,K,_,_,_,_,t,x,y,⟨pc,?_,?_⟩,g,next,xy,no⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ h z => mn.cross_earlier q cut h z
  intro m M _ _ _ _ t' h z c a' b' cc lt pair
  exact Classical.byContradiction fun neq => lower _ cc lt
    ⟨_,_,_,_,_,q.cross_stage cut hist z.base h,z,pair,neq⟩

end IU13B2.Dyadic.InternalTree.Loom
