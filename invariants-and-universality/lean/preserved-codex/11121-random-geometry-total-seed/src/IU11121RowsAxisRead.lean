import IU11121RowsRankProbe
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


variable {x' b' c' f' g' L' U' I' X' Y' B' μ' : W.obj}
variable {c₀ f₀ b₁ c₁ f₁ g₁ r₁ : V.obj}
variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V j x b c f g)
include G P

theorem axis_probe (A : Data V V.omega y b₁ c₁ f₁ g₁)
    (A' : Data W W.omega x' b' c' f' g') (arr : ArrayBit R U')
    (rank : Ranks V y b₁ g₁ r₁) (unit : OpenUnit V (V.app g₁ y) i)
    (rank' : Ranks W x' b' g' L') (int : Interval W.toSets I')
    (wide : Lens V R.bits R.space j x w q) (col : Col V w j l m) (hm : V.mem m k)
    (ax : Axis V j x y v s) (out : Outcome R U' l v I' L' X')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map F V.omega Q) (of' : V.Onto F V.omega Q) (mn : V.mem n V.omega) (t : V.obj) :
    ∃ d, V.mem d b ∧ (∀ z, V.mem z d ↔ V.mem z x ∧ V.mem (V.app r₁ (V.app s z)) i ∧
      Probe V F n t (V.app r₁ (V.app s z))) ∧
      (ReadsEvent R j w d ↔ Probe W (R.old F) (R.old n) (R.old t) (W.app X' (R.old m))) := by
  obtain ⟨_,axis,loc⟩ := ax
  obtain ⟨h,p,narrow,comp,view⟩ := combine_views R A.alg.1 wide axis
  obtain ⟨mX,_,U,tr,rx⟩ := out
  have old := (lift_mem R _ _).mpr hm
  have recU := tr.2.2.1 _ old
  have bl : BlockRead R U' h (W.app U (R.old m)) := by
    refine ⟨recU.1,fun n hn => ?_⟩
    rw [tr.2.2.2 _ _ hm hn,comp _ hn,col _ (axis.mh.2 _ hn).1,loc _ hn]
  have inI := (mX.2 _ old).1
  rw [rx _ old] at inI
  obtain ⟨a,ma,spec,read⟩ := rank_probe R G A narrow arr bl recU rank A' rank'
    unit int inI sq mf of' mn t
  obtain ⟨d,md,pd,_⟩ := axis.law_readout P A ma
  obtain ⟨u,_,pu,_⟩ := wide.law_readout G P md
  have coeff : Pre V.toSets R.space p a u := by
    intro z
    rw [pu,pd]
    exact and_congr_right fun mz => by rw [view _ mz,and_iff_right (wide.mp.2 _ mz).1]
  refine ⟨d,md,?_,?_⟩
  · intro z
    rw [pd,spec]
    exact and_congr_right fun mz => and_iff_right (axis.mp.2 _ mz).1
  rw [read_iff_filter P R G md wide pu,← read_iff_filter A R G ma narrow coeff,read,rx _ old]

end
end IU11121.Spectra.FreshRows
