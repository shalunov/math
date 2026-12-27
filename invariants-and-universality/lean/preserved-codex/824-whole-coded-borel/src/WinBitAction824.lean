import WinBitRun824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets) {s : Fn M} {E T : M.obj}

theorem alternating_owner (t : Game.turns M.toSets E) (side : Bool) (n : N M) :
    Game.owner M.toSets E side ⟨(playerIndex side n).v,(playerIndex side n).ok⟩ := by
  have a : M.mem (ev n).v E := by
    apply D.ind (r:=fun i => M.mem (ev i).v E) _ _ _ n
    · let i := Num.norm (V.root M)
      exact (i.add i).v.mem (V.const E)
    · rw [ev0]; exact t.2.1
    · intro i u
      rw [evS]
      exact (t.2.2 _ (S (ev i)).ok).mpr (fun p => ((t.2.2 _ (ev i).ok).mp p) u)
  cases side
  · exact iff_of_false (fun p => ((t.2.2 _ (ev n).ok).mp p) a) Bool.false_ne_true
  · exact iff_of_true a rfl

def readsAction (s : Fn M) (side : Bool) (T : M.obj) :=
  ∀ (n : N M) (u : M.obj), M.Map u (playerIndex side n).v M.two →
    M.app T u = (strategyAction side s u).v

include h
theorem finite_strategy (hs : Inside s) (side : Bool) :
    ∃ T, Game.strategy M.toSets T ∧ readsAction s side T := by
  obtain ⟨H,w⟩ := Game.finite_domain h
  obtain ⟨T,Y,m,e⟩ := donor_map h (strategyActionD side hs (V.root M)).v H
  refine ⟨T,⟨H,w,m.1,?_⟩,?_⟩
  · intro u g
    exact ⟨(e u g).symm ▸ strategyAction_range side s u,(m.2 u g).2⟩
  · intro n u mu
    exact e u ((w u).mpr ⟨⟨_,(playerIndex side n).ok⟩,mu⟩)

theorem read_obedience (hs : Inside s) (side : Bool) (t : Game.turns M.toSets E)
    (d : readsAction s side T) (a : Real M)
    (o : Game.obeys M.toSets E T (binary a) side) (n : N M) :
    bit a (playerIndex side n) = IU823FO.bool (ownStream side s a n) := by
  let k := playerIndex side n
  obtain ⟨u,m,b⟩ := Game.initial h (bit_graph_real h a) ⟨k.v,k.ok⟩
  have f : M.app T u = M.app (binary a) k.v := o _ (alternating_owner t side n) _ m b
  have e : bit a k = strategyAction side s u :=
    N.ext ((bit_graph_read h a k).symm.trans (f.symm.trans (d n u m)))
  have g := (agrees_word h a (n:=k) m).mpr b
  rw [strategyAction,bitRound_spec h side (n:=n) m,← ownStream_causal side hs (n:=n) g] at e
  exact e
end Brief824.Degree
