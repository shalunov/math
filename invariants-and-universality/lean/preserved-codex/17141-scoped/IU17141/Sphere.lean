import IU17141.Cells
import IU17141.TriCount

namespace PlanarHost
universe u

/-- Combinatorial sphere triangulation of the original plane map with a
designated all-new face. Together with triangulateBound and triangulateAdj
this is the bounded-degree augmentation on lines 29–48. -/
theorem sphereExtension {V : Type u} [Finite V] {G : SimpleGraph V} (F : FaceSystem G)
    (hc : G.Connected) (hm : PlaneMap F) :
    Sphere (triangulate F) (.inr (outerA F)) (.inr (outerB F)) (.inr (outerC F)) := by
  refine ⟨triangulateConnected F hc, triCount F hm.2,
    Cells.cell F, ?_, Cells.cyclic F, Cells.adjacent F, Cells.unique F, Cells.dual F hm.1⟩
  exact ⟨outerFace F, _, _, _, rfl, rfl, rfl, ear_outer (F.ge _)⟩

end PlanarHost
