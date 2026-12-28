import IU13BStagesDecode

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

open IU11121.Forcing.Syntax IU13B.ModelBT.Wadge.Projective.Candidate


theorem actual_rules (it : Iteration M W R H B) (hd : M.mem d M.omegaTwo) (k' : Cut M W d C) :
    let L := Cross.graph (cut_order it.orderOn k')
    Ordered M C L.edges ∧ Rules M C L.edges d := by
  intro L
  have oc := ord_mem M.laws.omegaTwo_spec.1.1 hd
  have laws := cut_projection it oc k'
  have o := Certificate.ordered L
  rw [show L.carrier = C from graph_carrier _] at o
  refine ⟨o,?_⟩
  intro p hp
  constructor
  · intro t ht
    obtain ⟨x,v,eq⟩ := ((it.conditions _).mp ((k' _).mp hp).1).1.1 t ht
    exact ⟨x,v,eq,((k' _).mp hp).2 x ⟨v,show M.mem (M.ordered x v) p from eq ▸ ht⟩⟩
  intro a ha
  obtain ⟨q,pr⟩ := prefix_exists M p a
  obtain ⟨hq,eq,g₁,g₂⟩ := laws.restrict _ (M.laws.omegaTwo_spec.1.1.1 _ hd _ ha) _ _ hp pr
  refine ⟨q,hq,pr,(L.edge _ _).mpr ⟨hp,hq,eq⟩,?_,?_⟩
  · intro u hu e' l
    exact (L.edge _ _).mpr ⟨hq,hu,g₁ _ hu e' ((L.edge _ _).mp l).2.2⟩
  intro u hu e' l
  obtain ⟨r,hr,rp,ru⟩ := g₂ _ hu e' ((L.edge _ _).mp l).2.2
  exact ⟨r,hr,(L.edge _ _).mpr ⟨hr,hp,rp⟩,(L.edge _ _).mpr ⟨hr,hu,ru⟩⟩

end IU13B1.PrefixFilter
