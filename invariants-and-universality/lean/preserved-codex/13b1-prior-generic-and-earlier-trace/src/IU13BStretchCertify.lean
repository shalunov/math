import IU13BStretchMark

namespace IU13B1.Stretch
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}


variable (v₀ : Projection M C E S R π)

variable {B' L' H' : N.obj} (v' : Fibre ι C E π G B' L') (g : Induced M T S R G)
    (cp : Closed M T C E S R π)

variable (k' : Agenda M T C E S R π w) (vis : Visible ι I G)

include v₀ v' g vis k' in
theorem certify (u : Done N B' L' (ι.j w) (ι.j t) H') :
    Mark N (ι.j C) (ι.j E) (ι.j π) I (ι.j w) (ι.j t) N.omega H' := by
  refine ⟨u.start,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,m',rfl⟩ := (v'.points _).mp (u.inside _ hp)
    exact ⟨(ι.mem _ _).mpr hx,(on_image v₀ vis x hx).mpr m'⟩
  · intro p hp q eq
    have vp := u.inside _ hp
    obtain ⟨x,hx,m',rfl⟩ := (v'.points _).mp vp
    obtain ⟨a,j,hz,ia,rfl⟩ := IU13B1.Large.Emb.Eval.old_edge ι eq
    obtain rfl := ι.inj _ _ ia
    have vq := (v'.points _).mpr
      ⟨_,(v₀.above.2.1 _ _ hz).2,g.up _ m' _ (v₀.mono _ _ hz),rfl⟩
    exact u.up _ hp _ ((v'.edge _ _ vp vq).mpr hz)
  · intro p hp q hq
    obtain ⟨r,hr,i,j⟩ := u.dir _ hp _ hq
    have vp := u.inside _ hp
    have vq := u.inside _ hq
    have vr := u.inside _ hr
    obtain ⟨x,_,_,rfl⟩ := (v'.points _).mp vp
    obtain ⟨y,_,_,rfl⟩ := (v'.points _).mp vq
    obtain ⟨z,_,_,rfl⟩ := (v'.points _).mp vr
    exact ⟨_,hr,(ι.graph _ _ _).mpr ((v'.edge _ _ vr vp).mp i),
      (ι.graph _ _ _).mpr ((v'.edge _ _ vr vq).mp j)⟩
  · intro i hi
    obtain ⟨p,a',l⟩ := u.resolves _ hi
    exact ⟨_,_,((transfer_schedule ι k').1.2 _ hi).2,a',l⟩

end IU13B1.Stretch
