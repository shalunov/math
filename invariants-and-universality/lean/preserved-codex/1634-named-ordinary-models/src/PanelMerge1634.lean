import GridCoverage1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

include B v s in
theorem all_grid (t : Coherent T U)
    (l : pair q T.base ∈ P.locked.orderCode) (m : pair q U.base ∈ P.locked.orderCode) :
    ∃ p d e r, GView C p d e r ∧ Overlap T U p ∧ PriorGrid T U b d e r := by
  obtain ⟨w,wm,k⟩ := tight_rows B v l m
  obtain ⟨D,y,sub,lin,maxi⟩ := grid_walk B v T U (B.transitive P.locked.carrier_mem wm)
  obtain ⟨p,d,e,r,h,o,hit⟩ := grid_fuse B v s wm y sub lin
  have a := reach_all B v s t sub maxi k h o hit
  exact ⟨_,_,_,_,h,k _ o,fun _ i _ => reach_task B sub hit i (a _ i)⟩

include B v s in
theorem panel_merge (t : Coherent T U)
    (l : pair q T.base ∈ P.locked.orderCode) (m : pair q U.base ∈ P.locked.orderCode) :
    ∃ z : C.graph.Conditions, pair z.val T.code ∈ C.graph.orderCode ∧
      pair z.val U.code ∈ C.graph.orderCode := by
  obtain ⟨p,d,e,r,h,o,u⟩ := all_grid B v s t l m
  have k (W : GPanel C) (a : W = T ∨ W = U) (n : pair p W.base ∈ P.locked.orderCode) :
      pair (GData p d e r) W.code ∈ C.graph.orderCode := by
    obtain ⟨j,f⟩ := u.past B v s t h W a
    have g {x} (m : x ∈ W.d) : x ∈ Slice b W.d := mem_sep.mpr ⟨m,W.view.graph.1 m⟩
    refine gdata_order B h W.view n ⟨fun _ v => j.1 (g v),fun _ i _ k =>
      (j.2 _ (g i) _ (g k)).trans (edge_slice_iff (W.view.graph.1 i) (W.view.graph.1 k)
        W.view.graph)⟩ ?_
    intro x m
    obtain ⟨i,_,A,_,rfl⟩ := mem_prod.mp (W.view.entries.2.1 m)
    obtain ⟨z,v',b⟩ := (W.view.admits B s m).lands B v.second.1 W.view.graph.1
    exact f ((crop_at B W.view.entries.1).mpr ⟨m,z,W.view.graph.1 v',b⟩)
  exact ⟨⟨_,h.valid⟩,k T (.inl rfl) o.left,k U (.inr rfl) o.right⟩
end IU1634.Internal
