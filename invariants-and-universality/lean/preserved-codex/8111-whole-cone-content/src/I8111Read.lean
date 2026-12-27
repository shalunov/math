import I8111Sigma

/-! The actual internal interleaving map and both winners of any real-coded Borel board. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical Tower
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {E Z : M.obj}


def separation (M : Model.{u}) : Chart.Continuous (chart (ordinary M)) (plays M) where
  map := fun p => separate M p.val
  raw := fun z => addr (separate M z)
  defn := fun v => separateD v
  correct := fun _ => rfl
  mod := by
    intro x n
    refine ⟨ev n,fun y h => ?_⟩
    change cut x.val (ev n) = cut y.val (ev n) at h
    have eq (i : N M) (l : i < ev n) : read M x.val i.v = read M y.val i.v := by
      rw [← cut_get _ l,h,cut_get _ l]
    change Prefix (firstSeq M x.val) (firstSeq M y.val) n ∧
      Prefix (lastSeq M x.val) (lastSeq M y.val) n
    exact ⟨fun i l => congrArg (asN M) (eq _ (trans (next _) (evlt l))),
      fun i l => congrArg (asN M) (eq _ (evlt l))⟩

theorem board_borel_of_code {z : Real M} (b : IU8111DC.Reads z (WinSet M W)) :
    (chart (ordinary M)).Borel ((chart (ordinary M)).test (board M W)) := by
  have h : (plays M).Borel (WinSet M W) := to_borel (playBasis M) ⟨z,b⟩
  have e : (chart (ordinary M)).test (board M W) =
      fun x => WinSet M W ((separation M).map x) := by
    funext x
    exact propext ((board_iff M W x.val).trans (and_iff_right x.2))
  rw [e]
  exact (separation M).preimage h

theorem coded_board_determined (ac : Brief824.Relative.choice M.toSets) {z : Real M}
    (b : IU8111DC.Reads z (WinSet M W)) : IU823FO.Wins M W True ∨ IU823FO.Wins M W False := by
  have h := borel_determined ac (board_borel_of_code b)
  unfold Determined at h
  rwa [board_wins_iff,board_wins_iff] at h

end IU8111DC.TreeGame.Challenge
