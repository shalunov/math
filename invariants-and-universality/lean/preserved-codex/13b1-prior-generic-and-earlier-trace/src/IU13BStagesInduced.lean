import IU13BStagesTrace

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

def Preimages (M : ZFCModel.{0}) (T C E S : M.obj) :=
  ∀ X, M.mem X T → ∃ Y, M.mem Y T ∧ ∀ p,
    M.mem p Y ↔ M.mem p C ∧ ∃ q, M.mem q S ∧ M.mem q X ∧ M.atPair E p q

include h z in
theorem induced (sep : Preimages M T C E S) :
    Induced M T S R (Motion.View M S Z) := by
  refine ⟨fun _ i' => i'.1,?_,?_,?_⟩
  · intro p hp q eq
    have sq := h.projection.below.2.1 _ _ eq
    exact ⟨sq.2,z.up _ hp.2 _ ((h.edges _ _ sq.1 sq.2).mp eq)⟩
  · intro p hp q hq
    obtain ⟨r,hr,er,eq⟩ := z.dir _ hp.2 _ hq.2
    have v' := projected h z r hr
    exact ⟨_,v',(h.edges _ _ v'.1 hp.1).mpr (h.strongest _ (z.valid _ hr) _ hp.1 er),
      (h.edges _ _ v'.1 hq.1).mpr (h.strongest _ (z.valid _ hr) _ hq.1 eq)⟩
  intro X hx
  obtain ⟨Y,hy,crit⟩ := sep _ hx
  obtain ⟨p,hp,i'|u'⟩ := z.resolves _ hy
  · obtain ⟨_,q,sq,xq,eq⟩ := (crit _).mp i'
    exact ⟨q,⟨sq,z.up _ hp _ eq⟩,.inl xq⟩
  refine ⟨_,projected h z p hp,.inr ?_⟩
  intro q eq xq
  have sq := (h.projection.below.2.1 _ _ eq).1
  obtain ⟨r,i',j'⟩ := h.projection.extend _ (z.valid _ hp) _ eq
  have a' := (h.projection.above.2.1 _ _ i').1
  exact u' _ i' ((crit r).mpr ⟨a',q,sq,xq,h.projection.above.2.2 _ _ _ (h.weaker _ a')
    ((h.edges _ _ (h.projection.map.2 _ a').1 sq).mp j')⟩)

end IU13B1.PrefixFilter
