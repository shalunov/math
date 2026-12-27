import IU13BLGames

/-! Apply reflection to the two *specific* coded transcripts produced by
the same-model obstruction. The two stage definitions, when available,
can use different matrices and different parameters. This theorem does
not posit strategies, membership absoluteness, or a source of generic
filters. It isolates the remaining nonlocal requirements. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
  {F d k r x y a b n s t p q z u v i j W : M.obj}
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection
variable {B A S α h P : M.obj}
open Rank
variable {I D H Q R T V C : M.obj}

theorem joint_game (w : words M F) (m : M.Map d F M.omega)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (p : M.Product (M.power M.omega) (M.power M.omega) P)
    (fail : Undecided M T C P W I) :
    ∃ A D Q H, M.sub A P ∧ Sections M (M.power M.omega) C A ∧ Traces M T C A ∧
      complement M P A D ∧ coded_payoff M P I A Q ∧ coded_payoff M P I D H ∧
      ¬toSquare M P T W A ∧ ¬toSquare M P T W D ∧ ¬BorelSquare M P T A ∧
      ∀ B S h k, Bank13B2.output M M.omegaTwo M.omegaOne M.omega B →
        (∀ u, real M u → ∃ α, M.mem α M.omegaTwo ∧ Occurs M B α u) →
        Stationary M S → LocalDefinitions M B S h k A → LocalDefinitions M B S h k D →
        Numbering M k ∧ SigmaTwo M A ∧ SigmaTwo M D ∧
        ∃ r t, real M r ∧ real M t ∧ Outcomes M F d k r t Q ∧ Outcomes M F d k t r H ∧
         ((¬determined M I A ∧ Counterplays M F d k r t) ∨
          (¬determined M I D ∧ Counterplays M F d k t r)) := by
  obtain ⟨A,D,Q,H,a,sec,tr,cd,q,z,l,g,u,no⟩ := fail
  refine ⟨A,D,Q,H,a,sec,tr,cd,q,z,l,g,u,?_⟩
  intro B S h k bank cover s la ld
  obtain ⟨N,sa,sd,r,t,hr,ht,b,v,y,j⟩ := reflected_outcomes bank cover s la ld w m wf c p a cd q z
  exact ⟨N,sa,sd,r,t,hr,ht,b,v,no.imp (fun n => ⟨n,y n⟩) (fun n => ⟨n,j n⟩)⟩

end IU13B.ModelBT.Wadge.Projective
