import WinBitAction824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets) {s : Fn M} {E q r T : M.obj}

/-- The reconstituted play retains the original natural strategy, including
every component of its natural moves that the bit payoff does not inspect. -/
theorem restore_play (hs : Inside s) (side : Bool) (a : Real M)
    (g : ∀ n, bit a (playerIndex side n) = IU823FO.bool (ownStream side s a n)) :
    ∃ p : Plays M, IU8111DC.follows (side = true) s p ∧
      IU823FO.join (tape p.1.val) (tape p.2.val) = a := by
  have x := otherStream_inside side a
  have y := ownStream_inside side hs a
  cases side
  · refine ⟨(⟨_,x⟩,⟨_,y⟩),?_,?_⟩
    · intro i
      rw [ite_eq_right Bool.false_ne_true]
      exact playsII hs x i
    · apply Real.by_bit
      intro i
      rcases parity i with ⟨n,rfl|rfl⟩
      · exact ((join_spec _ _ n).1.trans (x.bit_tape n)).trans (bit_bool a (ev n))
      · exact ((join_spec _ _ n).2.trans (y.bit_tape n)).trans (g n).symm
  · refine ⟨(⟨_,y⟩,⟨_,x⟩),?_,?_⟩
    · intro i
      rw [ite_eq_left rfl]
      exact playsI hs x i
    · apply Real.by_bit
      intro i
      rcases parity i with ⟨n,rfl|rfl⟩
      · exact ((join_spec _ _ n).1.trans (y.bit_tape n)).trans (g n).symm
      · exact ((join_spec _ _ n).2.trans (x.bit_tape n)).trans (bit_bool a (S (ev n)))

include h
theorem binary_winning_strategy (hs : Inside s) (side : Bool)
    (win : ∀ p : Plays M, IU8111DC.follows (side = true) s p →
      (I M.toSets q (binary (IU823FO.join (tape p.1.val) (tape p.2.val))) r ↔ side = true))
    (t : Game.turns M.toSets E) :
    ∃ T, Game.strategy M.toSets T ∧ Game.wins M.toSets E q r T side := by
  obtain ⟨T,u,v⟩ := finite_strategy h hs side
  refine ⟨T,u,?_⟩
  intro x rx d
  let a := streamReal M x
  have e : binary a = x := graph_streamReal (M:=M) h rx
  have z : Game.obeys M.toSets E T (binary a) side := by rw [e]; exact d
  obtain ⟨p,f,l⟩ := restore_play hs side a (read_obedience h hs side t v a z)
  have c := win p f
  rwa [l,e] at c
end Brief824.Degree
