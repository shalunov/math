import IU13BSparseResponses

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B.ModelBT.Wadge IU16410.ZFCModel.Bank13B2
variable {κ δ μ V I L J Z g : M.obj}

open IU13B1.Tail

def Failure (M : ZFCModel.{0}) (δ κ F d k I A r s : M.obj) :=
  ¬determined M I A ∧ Counterplays M F d k r s ∧ NoLift M I A ∧
  Many M δ I A ∧ (∃ μ, Ultra M κ μ ∧ Responses M κ μ F d k r s) ∧
    ∀ k₀ μ, M.mem M.omega k₀ → Ultra M k₀ μ → Responses M k₀ μ F d k r s

theorem failure (w : Woodin M δ) (m : Large.Measurable M κ)
    (a : ¬determined M I A ∧ Counterplays M F d k r s ∧ NoLift M I A) :
    Failure M δ κ F d k I A r s := by
  obtain ⟨_,o,μ,u⟩ := m
  exact ⟨a.1,a.2.1,a.2.2,many w a.1,⟨_,u,simultaneous u o a.2.1⟩,fun _ _ i j =>
    simultaneous j i a.2.1⟩

def Games (M : ZFCModel.{0}) (δ κ F d k I A B X Y : M.obj) :=
  SigmaTwo M A ∧ SigmaTwo M B ∧
    ∃ r t, real M r ∧ real M t ∧ Outcomes M F d k r t X ∧ Outcomes M F d k t r Y ∧
     (Failure M δ κ F d k I A r t ∨ Failure M δ κ F d k I B t r)

theorem games (w : Woodin M δ) (m : Large.Measurable M κ) (z : BadGames M F d k I A B X Y) :
    Games M δ κ F d k I A B X Y := by
  obtain ⟨a,b,r,t,l,u,o,v,n⟩ := z
  exact ⟨a,b,r,t,l,u,o,v,n.imp (failure w m) (failure w m)⟩

end IU13B1.Sparse
