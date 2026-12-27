import IU11122RectangleAlgebra

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

theorem rect_eq (a : RectProduct V w x u) (b : RectProduct V w x v) : u = v :=
  V.laws.ext _ _ fun r => (a r).trans (b r).symm

theorem rect_add (cm : Cut V.toSets t) (cx : Cut V.toSets x)
    (cy : Cut V.toSets y) (cz : Cut V.toSets z)
    (du : RectProduct V t x u) (dv : RectProduct V t y v) (dw : RectProduct V t z w)
    (ad : Add V.toSets x y z) : Add V.toSets u v w := by
  have cu := rect_cut cm cx du
  have cv := rect_cut cm cy dv
  by_cases et : t=V.empty
  · subst t
    exact .inl ⟨rect_empty_right (rect_flip cm cx du),
      (rect_empty_right (rect_flip cm cy dv)).trans (rect_empty_right (rect_flip cm cz dw)).symm⟩
  rcases ad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨nx,ny,nz,rule⟩
  · exact .inl ⟨rect_empty_right du,rect_eq dv dw⟩
  · exact .inr (.inl ⟨rect_empty_right dv,rect_eq du dw⟩)
  have nu := rect_ne cm cx du et nx
  have nv := rect_ne cm cy dv et ny
  refine .inr (.inr ⟨nu,nv,rect_ne cm cz dw et nz,?_⟩)
  intro r
  constructor
  · intro mr
    have pr := ((dw _).mp mr).1
    refine ⟨pr,?_⟩
    obtain ⟨a,d,pa,pd,rfl⟩ := read_pos pr
    obtain ⟨i,j,pi,pj,mi,mem⟩ := (rect_fraction cm cz dw pa pd).mp mr
    obtain ⟨l,b,k,e,pb,pe,ml,mk,lt⟩ :=
      (actual_plus_iff cx cy nx ny (times_pos pd pi)).mp ((rule _).mp mem).2
    apply (actual_plus_iff cu cv nu nv pd).mpr
    refine ⟨_,_,_,_,times_pos pj pb,times_pos pj pe,rect_member cm cx du pj pb mi ml,
      rect_member cm cy dv pj pe mi mk,?_⟩
    calc
      _ = a*j*(b*e)*j := by ring
      _ < (l*e+k*b)*(d*i)*j := times_lt lt pj
      _ = _ := by ring
  rintro ⟨pr,plus⟩
  obtain ⟨a,d,pa,pd,rfl⟩ := read_pos pr
  obtain ⟨l,b,k,e,pb,pe,ml,mk,lt⟩ := (actual_plus_iff cu cv nu nv pd).mp plus
  have pl := frac_pos_left (cu.2.1 _ ml).1
  have pk := frac_pos_left (cv.2.1 _ mk).1
  obtain ⟨i,j,pi,pj,mi,mx,my⟩ := rect_common cm cx cy du dv pl pb pk pe ml mk
  refine (rect_fraction cm cz dw pa pd).mpr ⟨i,j,pi,pj,mi,(rule _).mpr
    ⟨positive (times_pos pa pj) (times_pos pd pi),?_⟩⟩
  apply (actual_plus_iff cx cy nx ny (times_pos pd pi)).mpr
  refine ⟨_,_,_,_,times_pos pb pi,times_pos pe pi,mx,my,?_⟩
  calc
    _ = a*(b*e)*(j*i*i) := by ring
    _ < (l*e+k*b)*d*(j*i*i) := times_lt lt (times_pos (times_pos pj pi) pi)
    _ = _ := by ring

end
end IU11122
