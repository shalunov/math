import IU13BStagesRestriction

namespace IU13B1.PrefixFilter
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

open IU13B1.Stretch
variable {π₀ E₀ S₀ J : M.obj}


theorem restrict_at (o : Ordered M C E) (law : Projections M C E)
    (ha : M.mem a M.omegaTwo) (s₀ : Cut M C a S) :
    ∃ R π, Restriction M C E a S R π := by
  obtain ⟨π,mp,k'⟩ := select_prefix law ha s₀
  obtain ⟨R,rel⟩ := M.relate S S (M.env E) (fun s => M.atPair (s 2) (s 0) (s 1)) (by int16410)
  change M.Rel S S R (M.atPair E) at rel
  have inside (p q) (h : M.atPair R p q) : M.mem p S ∧ M.mem q S := by
    obtain ⟨_,_,j',t',a'⟩ := rel.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) a'
    exact ⟨j',t'⟩
  have edge (p q) (h : M.atPair R p q) := (rel.2 _ _ (inside p q h).1 (inside p q h).2).mp h
  have lower : Ordered M S R :=
    ⟨fun _ hp => (rel.2 _ _ hp hp).mpr (o.1 _ ((s₀ _).mp hp).1),inside,
      fun _ _ _ i' j' => (rel.2 _ _ (inside _ _ i').1 (inside _ _ j').2).mpr
        (o.2.2 _ _ _ (edge _ _ i') (edge _ _ j'))⟩
  have at_p (p) (hp : M.mem p C) := law.restrict _ ha _ _ hp (k' _ hp)
  have best (p) (hp : M.mem p C) (q) (hq : M.mem q S) (l : M.atPair E p q) :=
    (at_p p hp).2.2.1 _ ((s₀ q).mp hq).1 ((s₀ q).mp hq).2 l
  refine ⟨R,π,s₀,⟨o,lower,mp,?_,?_⟩,rel.2,k',fun _ j' => (at_p _ j').2.1,best⟩
  · intro p q eq
    obtain ⟨hp,hq⟩ := o.2.1 _ _ eq
    have x := (mp.2 _ hq).1
    exact (rel.2 _ _ (mp.2 _ hp).1 x).mpr
      (best _ hp _ x (o.2.2 _ _ _ eq (at_p _ hq).2.1))
  intro p hp q eq
  have x := (inside _ _ eq).1
  obtain ⟨r,hr,hp',hq'⟩ := (at_p p hp).2.2.2 _ ((s₀ q).mp x).1 ((s₀ q).mp x).2 (edge _ _ eq)
  exact ⟨r,hp',(rel.2 _ _ (mp.2 _ hr).1 x).mpr (best _ hr _ x hq')⟩

end IU13B1.PrefixFilter
