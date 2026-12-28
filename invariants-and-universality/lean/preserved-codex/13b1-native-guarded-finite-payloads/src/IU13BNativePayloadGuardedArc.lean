import IU13BNativePayloadDebt

namespace IU13B1.RankClock
open IU16410 IU16410.ZFCModel

/-- A refinement of the actual annotated arc by an internal target guard.
    The guard is visible at the successor state, not supplied after a
    completed path. The physical readout still follows the given edge. -/
def GuardedArc (M : ZFCModel.{0}) (n mode L G v v' : M.obj) :=
  SignedArc M n mode L v v' ∧ M.mem v' G

theorem native_guarded_arcs (M : ZFCModel.{0}) (A B n mode L G : M.obj) :
    ∃ R, M.Rel A B R (GuardedArc M n mode L G) := by
  refine M.relate A B (push n (push mode (push L (M.env G))))
    (fun t => GuardedArc M (t 2) (t 3) (t 4) (t 5) (t 0) (t 1)) ?_
  simpa [push,GuardedArc] using
    (native_signed_arc_def M 5 6 7 0 1).both (D.atom M 1 8)

theorem native_guarded_arc_readout {M : ZFCModel.{0}} {n mode L G q q' w w' : M.obj}
    (h : GuardedArc M n mode L G (M.ordered q w) (M.ordered q' w')) :
    M.atPair L q q' ∧ PreservedColumns M n mode w w' ∧
      M.mem (M.ordered q' w') G := by
  obtain ⟨⟨p,v,p',v',e,e',arc,cols⟩,g⟩ := h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e'
  exact ⟨arc,cols,g⟩

end IU13B1.RankClock
