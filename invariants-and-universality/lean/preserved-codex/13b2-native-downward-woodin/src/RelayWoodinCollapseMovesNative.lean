import RelayLevyAlphabetNative
import RelayCollapsedLegalMovesNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU11121.Forcing IU11121.Extension

namespace IU13B2.Dyadic.InternalTree.Loom

/-- The interpreted Woodin rank supplies the actual δ-ranked move alphabet.
In its real Levy extension this gives the one internal enumeration and
least-legal choice maps, without assuming a ground enumeration or a new
natural-number carrier. Legal position totality remains a separate proof. -/
theorem woodin_collapse_move_choice {V : ZFCModel.{0}} {δ : V.obj}
    (wood : Woodin V δ) :
    ∃ H, levels V δ H ∧
      ∀ (G : Set V.obj) (g : Generic (levyOrder V δ) G),
        let M := levyPresentation V δ
        let E := extension M g
        ∃ F, E.Map F E.omega (check M g (V.app H δ)) ∧
          ∀ X R, (∀ x, E.mem x X → ∃ a, E.mem a (check M g (V.app H δ)) ∧ E.atPair R x a) →
          ∃ I L, E.Map I X E.omega ∧ E.Map L X (check M g (V.app H δ)) ∧
            ∀ x, E.mem x X → LeastLegal E R F x (E.app I x) ∧
              E.app L x = E.app F (E.app I x) ∧ E.atPair R x (E.app L x) := by
  obtain ⟨hi,H,v,_⟩ := wood
  obtain ⟨rho,m,_,onto⟩ := inaccessible_rank_enumeration hi v
  refine ⟨H,v,?_⟩
  intro G g
  refine levy_least_legal_auxiliary_moves g ⟨V.omega,hi.2.1⟩ m ?_
  intro a ha
  obtain ⟨i,hi,eq⟩ := onto a ha
  exact ⟨i,hi,eq ▸ (m.2 _ hi).2⟩

end IU13B2.Dyadic.InternalTree.Loom
