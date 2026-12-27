import DouchaCertifiedRawSuccessor16410

/-! Materialize the local bounded relation on the existing box.
A positive selected successor can be inserted by its actual marker
and pivot. No assertion that this relation is serial. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 98000000
set_option maxRecDepth 23500

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem raw_selected_pivot_edge_graph (M : ZFCModel.{0})
    (Box seed l id N depth paths lo hi n caps t : M.obj) :
    ∃ E, M.Rel Box Box E (fun before after => ∃ k pivot, RawSelectedPivotStep M seed l id
      M.omega M.empty M.one N depth paths lo hi n caps t k pivot before after) := by
  let env := push seed (push l (push id (push M.omega (push M.empty (push M.one (push N (push depth (push paths (push lo (push hi (push n (push caps (M.env t)))))))))))))
  exact M.relate Box Box env (fun e => ∃ k pivot, RawSelectedPivotStep M (e 2) (e 3) (e 4) (e 5) (e 6)
    (e 7) (e 8) (e 9) (e 10) (e 11) (e 12) (e 13) (e 14) (e 15) k pivot (e 0) (e 1))
    (D.some (D.some (dRawSelectedPivotStep M 7 8 9 10 11 12 13 14 15 16 17 18 19 20 1 0 2 3)))

theorem checked_selected_pivot_edge {Box seed l id N depth paths lo hi n caps t E b a k pivot : M.obj}
    (H : M.Rel Box Box E (fun before after => ∃ j x, RawSelectedPivotStep M seed l id
      M.omega M.empty M.one N depth paths lo hi n caps t j x before after))
    (before : M.mem b Box) (after : M.mem a Box)
    (Step : RawSelectedPivotStep M seed l id M.omega M.empty M.one N depth paths lo hi n caps t k pivot b a) :
    M.atPair E b a :=
  (H.2 _ _ before after).mpr ⟨k,pivot,Step⟩

end IU16410.DouchaMixed
