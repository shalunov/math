import O8111Play

/-! The open-board decision in the original model. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b c : Γ → M.obj}
variable {O U G X α β : M.obj} {x y n d : N M} {p q : Plays M}

namespace Reach

theorem open_wins (o : OpenHit M U O) (a : Data O X G) (b : Won O (root M)) :
    Wins M U True := by
  apply (wins_iff_empty U True).mpr
  refine ⟨_,opener_in O X G,fun p h => ?_⟩
  obtain ⟨n,m⟩ := eventually_hit a b h.1
  exact h.2 (iff_true_intro ((o.2 p).mpr ⟨n,(hit_left _ _ _).mp m⟩))

theorem avoid_wins (o : OpenHit M U O) (a : Data O X G) (b : ¬Won O (root M)) :
    Wins M U False := by
  apply (wins_iff_empty U False).mpr
  refine ⟨_,blocker_in X,fun p h => h.2 ⟨?_,False.elim⟩⟩
  intro e
  obtain ⟨n,t⟩ := (o.2 p).mp e
  exact never_hit a b h.1 n ((hit_left _ _ _).mpr t)

end Reach

theorem open_board_determined (M : Model.{u}) (U O : M.obj) (o : OpenHit M U O) :
    Wins M U True ∨ Wins M U False := by
  obtain ⟨X,G,a⟩ := Reach.data_exists O
  by_cases b : Reach.Won O (Reach.root M)
  · exact .inl (Reach.open_wins o a b)
  exact .inr (Reach.avoid_wins o a b)

theorem isOpen_board_determined (M : Model.{u}) (U : M.obj)
    (o : (plays M).IsOpen (WinSet M U)) : Wins M U True ∨ Wins M U False := by
  obtain ⟨O,h⟩ := (open_hit_iff M U).mp o
  exact open_board_determined M U O h

end IU8111DC
