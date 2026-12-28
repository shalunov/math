import IU13BStretchCertify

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

include v₀ v' vis k' in
theorem recover (u : Mark N (ι.j C) (ι.j E) (ι.j π) I (ι.j w) (ι.j t) N.omega H') :
    Done N B' L' (ι.j w) (ι.j t) H' := by
  obtain ⟨a',b',c',d',e'⟩ := u
  have o : N.sub H' B' := by
    intro p hp
    obtain ⟨l,r⟩ := b' _ hp
    obtain ⟨x,hx,rfl⟩ := (ι.members _ _).mp l
    exact (v'.points _).mpr ⟨x,hx,(on_image v₀ vis _ hx).mp r,rfl⟩
  refine ⟨a',o,?_,?_,?_⟩
  · intro p hp q eq
    have vp := o _ hp
    have vq := (v'.order.2.1 _ _ eq).2
    obtain ⟨x,_,_,rfl⟩ := (v'.points _).mp vp
    obtain ⟨y,_,_,rfl⟩ := (v'.points _).mp vq
    exact c' _ hp _ ((ι.graph _ _ _).mpr ((v'.edge _ _ vp vq).mp eq))
  · intro p hp q hq
    obtain ⟨r,hr,i,j⟩ := d' _ hp _ hq
    have vp := o _ hp
    have vq := o _ hq
    have vr := o _ hr
    obtain ⟨x,_,_,rfl⟩ := (v'.points _).mp vp
    obtain ⟨y,_,_,rfl⟩ := (v'.points _).mp vq
    obtain ⟨z,_,_,rfl⟩ := (v'.points _).mp vr
    exact ⟨_,hr,(v'.edge _ _ vr vp).mpr ((ι.graph _ _ _).mp i),
      (v'.edge _ _ vr vq).mpr ((ι.graph _ _ _).mp j)⟩
  · intro i hi
    obtain ⟨X,p,l,hp,xp⟩ := e' _ hi
    obtain rfl := map_at (transfer_schedule ι k').1 l
    exact ⟨p,hp,xp⟩

end IU13B1.Stretch
