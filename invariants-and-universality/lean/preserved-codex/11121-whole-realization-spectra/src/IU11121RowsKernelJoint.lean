import IU11121RowsBoundedSegment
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


def PreservesBase (V : ZFCModel.{0}) (i y z h : V.obj) :=
  ∀ x v, V.mem x i → V.mem v y → ∃ u, V.mem u z ∧
    V.app h (V.ordered x v) = V.ordered x u

theorem joint_push (pr : Probability V.toSets p d ν)
    (first : FirstMarginal V.toSets b y μ ν) (sig : Sigma V.toSets i b)
    (sy : Sigma V.toSets y c) (sz : Sigma V.toSets z r)
    (prod : Product V.toSets i b y c p d) (out : Product V.toSets i b z r w e)
    (mh : Meas V.toSets p d w e h) (base : PreservesBase V i y z h) :
    ∃ η, Probability V.toSets w e η ∧ FirstMarginal V.toSets b z μ η ∧
      IU11122.PushLaw V p d ν e h η := by
  obtain ⟨η,pη,pushη⟩ := IU11122.push_probability pr out.2.1 mh
  refine ⟨_,pη,?_,pushη⟩
  intro a ma
  obtain ⟨v,cv,ev⟩ := first a ma
  obtain ⟨u,cu⟩ := V.cartesian a z
  have mv := prod.2.2.1 _ ⟨_,_,ma,sy.2.1,cv⟩
  have mu := out.2.2.1 _ ⟨_,_,ma,sz.2.1,cu⟩
  refine ⟨_,cu,(pushη _ _ mu mv ?_).trans ev⟩
  intro t
  constructor
  · intro m
    obtain ⟨x,j,mx,mj,rfl⟩ := (cv _).mp m
    have xi := (V.laws.power_spec _ _).mp (sig.1 _ ma) x mx
    obtain ⟨l,ml,eq⟩ := base _ _ xi mj
    exact ⟨(prod_mem prod.1).mpr ⟨xi,mj⟩,by rw [eq]; exact (prod_mem cu).mpr ⟨mx,ml⟩⟩
  · rintro ⟨m,h'⟩
    obtain ⟨x,j,mx,mj,rfl⟩ := (prod.1 _).mp m
    obtain ⟨l,_,eq⟩ := base _ _ mx mj
    rw [eq] at h'
    exact (prod_mem cv).mpr ⟨((prod_mem cu).mp h').1,mj⟩

def KernelJoint (V : ZFCModel.{0}) (i b μ y w e Q ν : V.obj) :=
  Probability V.toSets w e ν ∧ FirstMarginal V.toSets b y μ ν ∧
    ∀ a, V.mem a e → (V.app ν a = V.empty ↔ AE V.toSets i b μ (VerticalNull V.toSets y Q a))

theorem kernel_joint (law : Law V i b μ p d ρ) (std : Standard V.toSets i b y c)
    (out : Product V.toSets i b y c w e) (ker : Kernel V.toSets i b y c Q) :
    ∃ ν, KernelJoint V i b μ y w e Q ν := by
  have sig := law.1.2.1.1
  obtain ⟨t,sam⟩ := kernel_sampler law.1 law.2.1 std ker
  obtain ⟨h,mh,rd⟩ := sampler_map sig out sam
  obtain ⟨ν,pr,first,pushν⟩ := joint_push law.2.2.1 (plane_sides law).1 sig sig std.2.1
    law.2.1 out mh fun x u mx mu => ⟨_,(sam.2.1.1.2 _ ((prod_mem law.2.1.1).mpr ⟨mx,mu⟩)).1,
      rd x u mx mu⟩
  refine ⟨_,pr,first,?_⟩
  intro a ma
  obtain ⟨v,_,_,mv,_,_,ev,_,null,_⟩ := sampler_events sig std.2.1 out sam ma
  have pre : Pre V.toSets p h a v := by
    intro s
    by_cases m : V.mem s p
    · obtain ⟨x,u,mx,mu,rfl⟩ := (law.2.1.1 _).mp m
      rw [and_iff_right m,rd _ _ mx mu,ev _ _ mx mu]
    exact iff_of_false (fun z => m ((V.laws.power_spec _ _).mp
      (law.2.1.2.1.1 _ mv) s z)) (fun z => m z.1)
  rw [pushν _ _ ma mv pre,null_plane_iff law mv,null μ]

end
end IU11121.Spectra.FreshRows
