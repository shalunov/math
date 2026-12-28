import IU11121RowsKernelJoint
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


def VerticalMap (V : ZFCModel.{0}) (i y f h : V.obj) :=
  ∀ x v, V.mem x i → V.mem v y → V.app h (V.ordered x v) = V.ordered x (V.app f v)

theorem vertical_map (prod : Product V.toSets i b y c p d)
    (out : Product V.toSets i b z r w e) (mf : Meas V.toSets y c z r f) :
    ∃ h, Meas V.toSets p d w e h ∧ VerticalMap V i y f h := by
  obtain ⟨A,hA⟩ := V.relate p w (V.env f)
    (fun s => ∃ x v u, s 0 = V.ordered x v ∧ V.atPair (s 2) v u ∧
      s 1 = V.ordered x u) (by sets16410)
  obtain ⟨h,mh,vh⟩ := select hA (by
    intro t mt
    obtain ⟨x,v,mx,mv,rfl⟩ := (prod.1 _).mp mt
    exact ⟨_,(prod_mem out.1).mpr ⟨mx,(mf.1.2 _ mv).1⟩,_,_,_,rfl,(mf.1.2 _ mv).2,rfl⟩)
  have rd : VerticalMap V i y f h := by
    intro x v mx mv
    obtain ⟨x',v',u,l,atf,j⟩ := vh _ ((prod_mem prod.1).mpr ⟨mx,mv⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
    rw [map_at mf.1 atf]
    exact j
  refine ⟨_,generated_read prod.2.1 out.2 mh ?_,rd⟩
  rintro a ⟨s,t,ms,mt,rect⟩
  obtain ⟨t',mt',pre⟩ := mf.2 t mt
  obtain ⟨u,cu⟩ := V.cartesian s t'
  have mu := prod.2.2.1 u ⟨_,_,ms,mt',cu⟩
  refine ⟨_,mu,?_⟩
  intro j
  by_cases m : V.mem j p
  · obtain ⟨x,v,mx,mv,rfl⟩ := (prod.1 _).mp m
    rw [prod_mem cu,pre,and_iff_right mv,and_iff_right m,rd _ _ mx mv,prod_mem rect]
  exact iff_of_false (fun z => m ((V.laws.power_spec _ _).mp (prod.2.1.1 _ mu) j z))
    (fun z => m z.1)

theorem graph_vertical (sig : Sigma V.toSets i b)
    (sy : Sigma V.toSets y c) (sz : Sigma V.toSets z r)
    (prod : Product V.toSets i b y c p d) (out : Product V.toSets i b z r w e)
    (mf : V.Map f y z) (mh : Meas V.toSets p d w e h) (read : VerticalMap V i y f h)
    (mF : V.Map F i y) (value : ∀ x, V.mem x i → V.app G x = V.app f (V.app F x))
    (gr : Graph V.toSets i b y p d μ F ν) :
    ∃ η, Graph V.toSets i b z w e μ G η ∧ IU11122.PushLaw V p d ν e h η := by
  obtain ⟨η,pη,first,pushη⟩ := joint_push gr.1 gr.2.1 sig sy sz prod out mh fun x v mx mv =>
    ⟨_,(mf.2 _ mv).1,read _ _ mx mv⟩
  refine ⟨_,⟨pη,first,?_⟩,pushη⟩
  intro a ma no
  obtain ⟨u,mu,pre⟩ := mh.2 _ ma
  rw [pushη _ _ ma mu pre]
  apply gr.2.2 _ mu
  rintro ⟨x,mx,m⟩
  apply no
  refine ⟨x,mx,?_⟩
  have t := ((pre _).mp m).2
  rw [read _ _ mx (mF.2 _ mx).1,← value _ mx] at t
  exact t

end
end IU11121.Spectra.FreshRows
