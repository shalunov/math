import IU13BSignedTrap

namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection Rank
variable {M : ZFCModel.{0}} {F d k r x y a b n s t p q z u v i j W : M.obj}
variable {B A S α h P I D H Q R T V C : M.obj}
set_option maxHeartbeats 1500000

open IU11121.Forcing IU11121.Extension IU13B1

def Obstruction (M : ZFCModel.{0}) :=
  ∃ T C P F d W I, (∀ U, M.mem U T ↔ CantorOpen M U) ∧ Generated M (M.power M.omega) T C ∧
    M.Product (M.power M.omega) (M.power M.omega) P ∧ words M F ∧
    M.Map d F M.omega ∧ M.InjOn d F ∧ M.Onto d F M.omega ∧
    WF M F d W ∧ complement M (M.power M.omega) W I ∧
    ∀ L : Line M, L.Valid → SequenceCover M T →
      ∃ A D Q H, M.sub A P ∧ Sections M (M.power M.omega) C A ∧ Traces M T C A ∧
        complement M P A D ∧ coded_payoff M P I A Q ∧ coded_payoff M P I D H ∧
        ¬toSquare M P T W A ∧ ¬toSquare M P T W D ∧ ¬BorelSquare M P T A ∧
        (¬determined M I A ∨ ¬determined M I D) ∧
        ∀ B S h k, Bank13B2.output M M.omegaTwo M.omegaOne M.omega B →
          (∀ u, real M u → ∃ α, M.mem α M.omegaTwo ∧ Occurs M B α u) →
          Stationary M S → Pairing M h → Numbering M k →
          BadRow M B S h k A D ∨ BadGames M F d k I A D Q H

theorem small_obstruction {δ κ : M.obj} {O : IU11121.Forcing.Order M.toSets}
    (A : Presentation O) {G : Set M.obj} (g : Generic O G)
    (w : Woodin M δ) (l : M.mem δ κ) (u : Large.Measurable M κ)
    (sm : Large.Small M δ A.carrier) :
    let E := extension A g
    Woodin E (check A g δ) ∧ E.mem (check A g δ) (check A g κ) ∧
      Large.Measurable E (check A g κ) ∧ (Conclusion E ∨ Obstruction E) := by
  intro E
  obtain ⟨a,b,c,t,v,p,f,i,z,y,top,sigma,prod,word,map,inj,onw,wf,co,fail⟩ :=
    SmallNames.extension_games A g w l u sm
  refine ⟨a,b,c,or_iff_not_imp_left.mpr fun n =>
    ⟨t,v,p,f,i,z,y,top,sigma,prod,word,map,inj,onw,wf,co,?_⟩⟩
  intro L val cover
  obtain ⟨X,Y,Q,H,sub,sec,tr,neg,q,h,j,k,r,nd⟩ := fail L val cover n
  exact ⟨X,Y,Q,H,sub,sec,tr,neg,q,h,j,k,r,nd,
    fun _ _ _ _ => row_or_game word map wf co prod sub neg q h nd⟩

/-- The original consistency premise alone gives a single countable
CH ground and an extension through each prescribed condition of
each small presented forcing. All the objects in each alternative
refer to that same extension. -/
theorem prepared_world (s : IU16410.Consistent Premise) :
    ∃ (M : ZFCModel.{0}) (δ κ : M.obj), Countable M.obj ∧
      M.Equinum (M.power M.omega) M.omegaOne ∧ Woodin M δ ∧ M.mem δ κ ∧
      Large.Measurable M κ ∧
      ∀ (O : IU11121.Forcing.Order M.toSets) (A : Presentation O), Large.Small M δ A.carrier →
        ∀ p, O.valid p → ∃ G, ∃ g : Generic O G, p ∈ G ∧
          Countable (extension A g).obj ∧
          Woodin (extension A g) (check A g δ) ∧
          (extension A g).mem (check A g δ) (check A g κ) ∧
          Large.Measurable (extension A g) (check A g κ) ∧
          (Conclusion (extension A g) ∨ Obstruction (extension A g)) := by
  obtain ⟨N,c,⟨δ,κ,w,l,u⟩,ch⟩ := Prepare.prepared s
  refine ⟨N,δ,κ,c,ch,w,l,u,?_⟩
  intro O A sm p a
  obtain ⟨G,g,q⟩ := generate O a
  exact ⟨G,g,q,extension_countable A g,small_obstruction A g w l u sm⟩

end IU13B.ModelBT.Wadge.Projective
