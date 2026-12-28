import IU11121RowsVerticalMap
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def GovernsGraph (V : ZFCModel.{0}) (i b μ p d F ν : V.obj) :=
  Graph V.toSets i b i p d μ F ν ∧
  ∀ η, Graph V.toSets i b i p d μ F η → ∀ a, V.mem a d → V.app ν a = V.empty →
    V.app η a = V.empty

theorem retract_laws (law : Law V i b μ p d ρ) (std : Standard V.toSets i b y c)
    (out : Product V.toSets i b y c w e) (real : Realizes V.toSets i b y w e μ Q f)
    (joint : KernelJoint V i b μ y w e Q ν) :
    ∃ F η u h, V.Map F i i ∧ GovernsGraph V i b μ p d F η ∧
      V.Map u y i ∧ V.InjOn u y ∧ Meas V.toSets w e p d h ∧ VerticalMap V i y u h ∧
      IU11122.PushLaw V w e ν d h η := by
  have sig := law.1.2.1.1
  have gn := (real.2 ν).mpr ⟨joint.1,joint.2.1,fun a ma => (joint.2.2 _ ma).mpr⟩
  obtain ⟨u,v,mu,mv,back⟩ := standard_retract law.1.1 std
  obtain ⟨h,mh,rh⟩ := vertical_map out law.2.1 mu
  obtain ⟨k,mk,rk⟩ := vertical_map law.2.1 out mv
  obtain ⟨F,mF,read⟩ := IU11122.compose_internal real.1 mu.1
  obtain ⟨η,gη,pushη⟩ := graph_vertical sig std.2.1 sig out law.2.1 mu.1 mh rh real.1 read gn
  have inj : V.InjOn u y := by
    intro j l mj ml eq
    rw [← back _ mj,eq,back _ ml]
  refine ⟨_,_,_,_,mF,⟨gη,?_⟩,mu.1,inj,mh,rh,pushη⟩
  intro ξ gξ a ma zero
  have undo (x) (mx : V.mem x i) : V.app f x = V.app v (V.app F x) := by
    rw [read _ mx,back _ (real.1.2 _ mx).1]
  obtain ⟨τ,gτ,pushτ⟩ := graph_vertical sig sig std.2.1 law.2.1 out mv.1 mk rk mF undo gξ
  obtain ⟨s,ms,hs⟩ := mh.2 _ ma
  obtain ⟨t,mt,ht⟩ := mk.2 _ ms
  have zs := (pushη _ _ ma ms hs).symm.trans zero
  have zt := (pushτ _ _ ms mt ht).symm.trans
    (((real.2 τ).mp gτ).2.2 s ms ((joint.2.2 _ ms).mp zs))
  apply split_null V.laws gξ.1 ma mt zt
  intro r mr diff
  apply gξ.2.2 _ mr
  rintro ⟨x,mx,m⟩
  obtain ⟨inside,miss⟩ := (diff _).mp m
  have fx := (real.1.2 _ mx).1
  have Fx := (mF.2 _ mx).1
  apply miss
  rw [ht,rk _ _ mx Fx,← undo _ mx,hs,rh _ _ mx fx,← read _ mx]
  exact ⟨(prod_mem law.2.1.1).mpr ⟨mx,Fx⟩,(prod_mem out.1).mpr ⟨mx,fx⟩,inside⟩

end
end IU11121.Spectra.FreshRows
