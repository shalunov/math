import IU13BGmSepBorel

/-! Internal two-game receiver, now all the way to the generated Borel
sigma-algebra. No hypothesis about standardness of M is needed. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {P A W D' I t F d Y : M.obj}

theorem same_model_two_games (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ U, M.mem U t ↔ CantorOpen M U)
    (w : words M F) (k : M.Map d F M.omega) (s : WF M F d W)
    (a : M.sub A P) (c : complement M P A D') (i : complement M (M.power M.omega) W I)
    (g : determined M I A) (g' : determined M I D')
    (l : ¬toSquare M P t W A) (l' : ¬toSquare M P t W D') :
    BorelSquare M P t A := by
  obtain ⟨Y,y⟩ := M.map_space M.omega M.omega
  obtain ⟨h,h'⟩ := IF_receiver z p y w k s a c i g g' l l'
  exact Sep.complementary z p y c h h'

theorem either_reduction (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ U, M.mem U t ↔ CantorOpen M U)
    (w : words M F) (k : M.Map d F M.omega) (s : WF M F d W)
    (a : M.sub A P) (c : complement M P A D') (i : complement M (M.power M.omega) W I)
    (g : determined M I A) (g' : determined M I D')
    (h : ¬ BorelSquare M P t A) :
    toSquare M P t W A ∨ toSquare M P t W D' := by
  by_cases l : toSquare M P t W A
  · exact .inl l
  · exact .inr (Classical.byContradiction fun q =>
      h (same_model_two_games z p w k s a c i g g' l q))

theorem square_games (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ U, M.mem U t ↔ CantorOpen M U) :
    ∃ F d W I, words M F ∧ M.Map d F M.omega ∧ M.InjOn d F ∧ M.Onto d F M.omega ∧
      WF M F d W ∧ complement M (M.power M.omega) W I ∧
      ∀ A, M.sub A P → ∃ D' R R', complement M P A D' ∧
        coded_payoff M P I A R ∧ coded_payoff M P I D' R' ∧
        (determined M I A → determined M I D' → ¬toSquare M P t W A → ¬toSquare M P t W D' →
          BorelSquare M P t A) := by
  obtain ⟨F,w,d,k,j,o⟩ := number_words M
  obtain ⟨W,s⟩ := tree_set M F d
  obtain ⟨I,i⟩ := M.cut (M.power M.omega) (M.env W)
    (fun s => ¬ M.mem (s 0) (s 1)) (by int16410)
  refine ⟨F,d,W,I,w,k,j,o,s,i,?_⟩
  intro A a
  obtain ⟨D',R,R',c,u,v⟩ := both_payoffs z I A
  exact ⟨D',R,R',c,u,v,same_model_two_games z p w k s a c i⟩

end IU13B.ModelBT.Wadge
