import CutBiMetric16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

open IU16411
variable {C : GroupCode M} {L f k : M.obj}

theorem completion_weight (D : MetricCuts G d) (N : NetMetric G C d Q L)
    (S : ZeroProjection C H L f) (hk : M.InfiniteCard k)
    (size : M.AtMost G.carrier k) (sep : Spread G k d) :
    ∃ t, BiMetric H t L ∧ WeightEq H t k := by
  obtain ⟨t,B⟩ := cut_bimetric (S.cuts N.cuts) S.sep
  obtain ⟨a,A,b,h⟩ := net_centers D N
  obtain ⟨p,P,c⟩ := graph_compose A S.hom.1
  refine ⟨t,B,weight_of_dense_centers B hk size ⟨P,?_⟩,lower_weight B k hk ?_⟩
  · intro U x hu hx
    have m := B.topology.subsets _ hu _ hx
    obtain ⟨q,r⟩ := B.basis _ m _ hu hx
    obtain ⟨z,hz,e⟩ := S.surj _ m
    obtain ⟨i,hi,y⟩ := h z hz q
    refine ⟨i,hi,r _ (P.2 _ hi).1 ?_⟩
    rw [c _ hi,← e]
    exact (S.reflect N.cuts hz (A.2 _ hi).1 _).mpr y
  obtain ⟨g,F,q,h⟩ := sep
  obtain ⟨u,V,l⟩ := graph_compose F P
  refine ⟨u,V,q,?_⟩
  intro i j hi hj hit
  have x := (F.2 _ hi).1
  have y := (F.2 _ hj).1
  rw [l _ hi,l _ hj,c _ x,c _ y,S.reflect N.cuts (A.2 _ x).1 (A.2 _ y).1,b _ _ x y] at hit
  exact h i j hi hj hit

end IU16410.DouchaMixed
