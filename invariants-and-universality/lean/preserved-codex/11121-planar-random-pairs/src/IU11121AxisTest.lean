import IU11121RankEvaluation
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {W : ZFCModel.{0}} (R : RandomOver V W k)
variable {F' X I L Y B' C' F'' G' : W.obj} {c' f' b₀ c₀ f₀ g₀ α l' : V.obj}
variable (G : Data V R.bits R.space R.events c' f' R.ν)
variable (P : Data V j y b c f g) (Q : Data V V.omega x b₀ c₀ f₀ g₀)
variable (dw : Data W W.omega Y B' C' F'' G')
include G P Q dw

theorem axis_test (arr : ArrayBit R F') (rank : Ranks V x b₀ g₀ l)
    (unit : OpenUnit V (V.app g₀ x) i) (rankW : Ranks W Y B' G' L)
    (wide : Lens V R.bits R.space j y w q) (col : Col V w j l' α) (hα : V.mem α k)
    (ax : Axis V j y x v s) (out : Outcome R F' l' v I L X)
    (hr : V.mem r x) (hi : V.mem (V.app l r) i) (ray : Ray V.toSets i (V.app l r) a) :
    ∃ d, V.mem d b ∧ (∀ o, V.mem o d ↔ V.mem o y ∧ V.mem (V.app l (V.app s o)) a) ∧
      (ReadsEvent R j w d ↔ LT W.toSets (W.app X (R.old α)) (W.app L (R.old r))) := by
  obtain ⟨z,axis,fz⟩ := ax
  obtain ⟨h,p,narrow,mh,mp⟩ := combine_views R Q.alg.1 wide axis
  obtain ⟨_,_,U,tr,rx⟩ := out
  have old := (lift_mem R _ _).mpr hα
  have recU := tr.2.2.1 _ old
  have bl : BlockRead R F' h (W.app U (R.old α)) := by
    refine ⟨recU.1,fun n hn => ?_⟩
    rw [tr.2.2.2 _ _ hα hn,mh _ hn,col _ (axis.mh.2 _ hn).1,fz _ hn]
  obtain ⟨e,he,_,pre⟩ := rank_pull_ray Q rank unit hi ray
  obtain ⟨d,hd,pd,_⟩ := axis.law_readout P Q he
  obtain ⟨u,_,pu,_⟩ := wide.law_readout G P hd
  have coeff : Pre V.toSets R.space p e u := by
    intro o
    rw [pu,pd]
    exact and_congr_right fun ho => by rw [mp _ ho,and_iff_right (wide.mp.2 _ ho).1]
  refine ⟨d,hd,?_,?_⟩
  · intro o
    rw [pd,pre]
    exact and_congr_right fun ho => and_iff_right (axis.mp.2 _ ho).1
  rw [rx _ old,read_iff_filter P R G hd wide pu,← read_iff_filter Q R G he narrow coeff]
  exact read_real_ray R G Q narrow arr bl recU rank unit dw rankW hr hi ray pre

end
end IU11121.ProductSpace
