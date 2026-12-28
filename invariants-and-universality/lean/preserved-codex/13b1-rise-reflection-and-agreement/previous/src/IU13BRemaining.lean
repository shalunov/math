import IU13BJointTrace

namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection Rank
variable {M : ZFCModel.{0}} {F d k r x y a b n s t p q z u v i j W : M.obj}
variable {B A S α h P I D H Q R T V C : M.obj}
set_option maxHeartbeats 1500000

open IU11121.Forcing IU11121.Extension IU13B1

def Gaps (M : ZFCModel.{0}) :=
  ∃ T C P F d W I, (∀ U, M.mem U T ↔ CantorOpen M U) ∧ Generated M (M.power M.omega) T C ∧
    M.Product (M.power M.omega) (M.power M.omega) P ∧ words M F ∧
    M.Map d F M.omega ∧ M.InjOn d F ∧ M.Onto d F M.omega ∧
    WF M F d W ∧ complement M (M.power M.omega) W I ∧
    ((∃ P, Prescriptions M P ∧ ¬Successor.Captured M P) ∨
      ∃ A D Q H, M.sub A P ∧ Sections M (M.power M.omega) C A ∧ Traces M T C A ∧
        complement M P A D ∧ Sections M (M.power M.omega) C D ∧ JointTrace M C A D ∧
        coded_payoff M P I A Q ∧ coded_payoff M P I D H ∧
        ¬toSquare M P T W A ∧ ¬toSquare M P T W D ∧ ¬BorelSquare M P T A ∧
        (¬determined M I A ∨ ¬determined M I D) ∧
        ((∀ B S h k, Bank13B2.output M M.omegaTwo M.omegaOne M.omega B →
          (∀ u, real M u → ∃ α, M.mem α M.omegaTwo ∧ Occurs M B α u) →
          Stationary M S → Pairing M h → Numbering M k → BadRow M B S h k A D) ∨
          ∃ k, Numbering M k ∧ BadGames M F d k I A D Q H))

theorem narrow (t : Failure M) : Gaps M := by
  obtain ⟨T,C,P,F,d,W,I,top,sigma,prod,w,m,i,o,wf,c,h⟩ := t
  refine ⟨T,C,P,F,d,W,I,top,sigma,prod,w,m,i,o,wf,c,?_⟩
  rcases h with b|⟨A,D,Q,H,sub,s,tr,cd,r⟩
  · exact .inl (Successor.missing top b)
  exact .inr ⟨A,D,Q,H,sub,s,tr,cd,Short.sections_neg sigma prod s cd,
    joint_trace top sigma prod cd tr,r⟩

/-- A consequence of the negation of the original assertion. The
universal quantifier includes every actual generic for a small
presentation over this ground. No global iteration is postulated. -/
theorem remaining (n : ¬Printed) :
    ∃ (M : ZFCModel.{0}) (δ κ : M.obj), Countable M.obj ∧
      M.Equinum (M.power M.omega) M.omegaOne ∧ Woodin M δ ∧ M.mem δ κ ∧
      Large.Measurable M κ ∧
      ∀ (O : IU11121.Forcing.Order M.toSets) (A : Presentation O), Large.Small M δ A.carrier →
        (∀ p, O.valid p → ∃ G, Generic O G ∧ p ∈ G) ∧
        ∀ G, ∀ g : Generic O G, Countable (extension A g).obj ∧
          Woodin (extension A g) (check A g δ) ∧
          (extension A g).mem (check A g δ) (check A g κ) ∧
          Large.Measurable (extension A g) (check A g κ) ∧ Gaps (extension A g) := by
  obtain ⟨N,δ,κ,c,ch,w,l,u,_⟩ := countermodel n
  refine ⟨N,δ,κ,c,ch,w,l,u,?_⟩
  intro O A sm
  refine ⟨fun _ t => generate O t,?_⟩
  intro G g
  obtain ⟨i,j,k,r⟩ := small_obstruction A g w l u sm
  exact ⟨extension_countable A g,i,j,k,narrow (failure (r.resolve_left fun h => n fun _ => ⟨_,h⟩))⟩

end IU13B.ModelBT.Wadge.Projective
