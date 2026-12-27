import IU13BLTraceUnion
import IU13BDySquare
import IU13BAgBoth

/-! Exact games left by any failure of a continuous test implication.
This is a necessary obstruction. It does not assume determinacy. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Lz Line.Intervals Line.Dyad
universe u
variable {M : ZFCModel.{u}} {L : Line M}
  {I J F f g A D A' D' P Q r t B T C W d H Y N E : M.obj}

def Undecided (M : ZFCModel.{u}) (T C P W Y : M.obj) :=
  ∃ D D' R R', M.sub D P ∧ Sections M (M.power M.omega) C D ∧ Traces M T C D ∧
    complement M P D D' ∧ coded_payoff M P Y D R ∧ coded_payoff M P Y D' R' ∧
    ¬toSquare M P T W D ∧ ¬toSquare M P T W D' ∧ ¬BorelSquare M P T D ∧
    (¬determined M Y D ∨ ¬determined M Y D')

theorem undecided_of_pair (w : words M H) (m : M.Map d H M.omega)
    (wf : WF M H d W) (co : complement M (M.power M.omega) W Y)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (a : M.sub D P) (sec : Sections M (M.power M.omega) C D) (tr : Traces M T C D)
    (b : ¬BorelSquare M P T D)
    (no : ∀ D', complement M P D D' → ¬toSquare M P T W D ∧ ¬toSquare M P T W D') :
    Undecided M T C P W Y := by
  obtain ⟨D',R,R',c,u,v⟩ := both_payoffs z Y D
  obtain ⟨s,t⟩ := no D' c
  refine ⟨D,D',R,R',a,sec,tr,c,u,v,s,t,b,?_⟩
  by_cases k : determined M Y D
  · exact .inr fun l => b (same_model_two_games z ct w m wf a c co k l s t)
  exact .inl k

theorem interval_obstruction (w : words M H) (m : M.Map d H M.omega) (inj : M.InjOn d H)
    (wf : WF M H d W) (co : complement M (M.power M.omega) W Y)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U) (c : Generated M (M.power M.omega) T C)
    (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (piece : PieceAgreement M T) (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (seg : Segment M L.X L.order L.z L.o I) (sp : Subspace M I t r)
    (b : Generated M I r B) (q : M.Product I I Q) (a : M.sub A Q)
    (sec : Sections M I B A) (test : Tests M I r B A) (bad : ¬BorelSquare M Q r A) :
    Undecided M T C P W Y := by
  obtain ⟨J,F,f,g,e⟩ := Line.Dyad.construct l seg
  obtain ⟨D,u,s⟩ := inverse_relation z e.exp.map A
  obtain ⟨sa,ta⟩ := interval_traces ct c e.exp top sp b s sec test
  exact undecided_of_pair w m wf co ct z u sa ta
    (fun x => bad (return_square e top sp b ct z q a s x)) fun _ cd =>
      dyadic_both w m inj wf ct z e.exp top sp b q s cd sec test (piece.interval e top sp ct)

end IU13B.ModelBT.Wadge.Rank
