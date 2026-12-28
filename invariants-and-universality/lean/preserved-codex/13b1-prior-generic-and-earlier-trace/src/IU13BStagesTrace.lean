import IU13BStagesBuild

namespace IU13B1.PrefixFilter
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f i j k m n p q r s t u v w x y : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}

open IU13B1.Stretch
variable {π₀ E₀ S₀ J : M.obj}

variable (h : Restriction M C E a S R π) (z : Induced M T C E Z)

include h z in
theorem projected (p) (hp : p ∈ Z) : M.app π p ∈ Motion.View M S Z :=
  ⟨(h.projection.map.2 _ (z.valid _ hp)).1,z.up _ hp _ (h.weaker p (z.valid _ hp))⟩

include h z in
theorem trace_exact : Stretch.Image M R π Z (Motion.View M S Z) := by
  intro s
  constructor
  · rintro ⟨hs,i'⟩
    exact ⟨s,i',(h.edges _ _ (projected h z s i').1 hs).mpr
      (h.strongest _ (z.valid _ i') _ hs (h.projection.above.1 _ (z.valid _ i')))⟩
  rintro ⟨p,hp,e'⟩
  have sq := h.projection.below.2.1 _ _ e'
  exact ⟨sq.2,z.up _ (projected h z _ hp).2 _ ((h.edges _ _ sq.1 sq.2).mp e')⟩

theorem viewed (vis : Visible ι I Z) (S : M.obj) :
    ∃ W, Visible ι W (Motion.View M S Z) := by
  obtain ⟨W,c'⟩ := N.cut I (N.env (ι.j S)) (fun s => N.mem (s 0) (s 1)) (by int16410)
  refine ⟨W,?_⟩
  intro p
  rw [c']
  constructor
  · rintro ⟨i,m⟩
    obtain ⟨q,hq,rfl⟩ := (vis _).mp i
    exact ⟨q,⟨(ι.mem _ _).mp m,hq⟩,rfl⟩
  rintro ⟨q,⟨i,j'⟩,rfl⟩
  exact ⟨(vis _).mpr ⟨_,j',rfl⟩,(ι.mem _ _).mpr i⟩

include h z in
theorem identifies (j' : Stretch.Image M R π Z G) :
    G = Motion.View M S Z := by
  ext s
  exact (j' s).trans ((trace_exact h z s).symm)

end IU13B1.PrefixFilter
