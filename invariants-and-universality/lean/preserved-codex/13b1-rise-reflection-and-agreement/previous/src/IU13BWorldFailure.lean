import IU13BPreparedWorld
import IU13BLineValid

namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection Rank
variable {M : ZFCModel.{0}} {F d k r x y a b n s t p q z u v i j W : M.obj}
variable {B A S α h P I D H Q R T V C : M.obj}
set_option maxHeartbeats 1500000

open IU11121.Forcing IU11121.Extension IU13B1

/-- A concrete failure of continuous agreement, stationary coding,
or homogeneous lifting. The universal quantifier in the row
alternative permits all choices of the common bank and stationary set. -/
def Failure (M : ZFCModel.{0}) :=
  ∃ T C P F d W I, (∀ U, M.mem U T ↔ CantorOpen M U) ∧ Generated M (M.power M.omega) T C ∧
    M.Product (M.power M.omega) (M.power M.omega) P ∧ words M F ∧
    M.Map d F M.omega ∧ M.InjOn d F ∧ M.Onto d F M.omega ∧
    WF M F d W ∧ complement M (M.power M.omega) W I ∧
    (¬SequenceCover M T ∨
      ∃ A D Q H, M.sub A P ∧ Sections M (M.power M.omega) C A ∧ Traces M T C A ∧
        complement M P A D ∧ coded_payoff M P I A Q ∧ coded_payoff M P I D H ∧
        ¬toSquare M P T W A ∧ ¬toSquare M P T W D ∧ ¬BorelSquare M P T A ∧
        (¬determined M I A ∨ ¬determined M I D) ∧
        ((∀ B S h k, Bank13B2.output M M.omegaTwo M.omegaOne M.omega B →
          (∀ u, real M u → ∃ α, M.mem α M.omegaTwo ∧ Occurs M B α u) →
          Stationary M S → Pairing M h → Numbering M k → BadRow M B S h k A D) ∨
          ∃ k, Numbering M k ∧ BadGames M F d k I A D Q H))

theorem failure (a : Obstruction M) : Failure M := by
  obtain ⟨L,v⟩ := Line.Cuts.line M
  obtain ⟨t,b,p,f,i,z,y,top,sigma,prod,word,map,inj,onw,wf,co,g⟩ := a
  refine ⟨t,b,p,f,i,z,y,top,sigma,prod,word,map,inj,onw,wf,co,?_⟩
  by_cases c : SequenceCover M t
  · obtain ⟨A,D,Q,H,sub,sec,tr,neg,q,h,j,k,r,nd,bad⟩ := g L v c
    refine .inr ⟨A,D,Q,H,sub,sec,tr,neg,q,h,j,k,r,nd,?_⟩
    apply or_iff_not_imp_right.mpr
    intro no B S x n bank cover stat pair nu
    exact (bad B S x n bank cover stat pair nu).resolve_right fun f => no ⟨n,nu,f⟩
  exact .inl c

/-- This extracts the precise alternatives in a counterexample
to the *original* consistency implication. No arbitrary model is
assumed to be well founded. -/
theorem countermodel (n : ¬Printed) :
    ∃ (M : ZFCModel.{0}) (δ κ : M.obj), Countable M.obj ∧
      M.Equinum (M.power M.omega) M.omegaOne ∧ Woodin M δ ∧ M.mem δ κ ∧
      Large.Measurable M κ ∧
      ∀ (O : IU11121.Forcing.Order M.toSets) (A : Presentation O), Large.Small M δ A.carrier →
        ∀ p, O.valid p → ∃ G, ∃ g : Generic O G, p ∈ G ∧
          Countable (extension A g).obj ∧
          Woodin (extension A g) (check A g δ) ∧
          (extension A g).mem (check A g δ) (check A g κ) ∧
          Large.Measurable (extension A g) (check A g κ) ∧ Failure (extension A g) := by
  have h : IU16410.Consistent Premise := Classical.byContradiction fun f => n fun s => (f s).elim
  obtain ⟨N,δ,κ,c,ch,w,l,u,q⟩ := prepared_world h
  refine ⟨N,δ,κ,c,ch,w,l,u,?_⟩
  intro O A sm p a
  obtain ⟨G,g,y,d,i,j,k,r⟩ := q O A sm p a
  exact ⟨G,g,y,d,i,j,k,failure (r.resolve_left fun t => n fun _ => ⟨_,t⟩)⟩

end IU13B.ModelBT.Wadge.Projective
