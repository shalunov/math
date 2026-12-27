import GreedyChoice16410
import LiteralCollapse16410
import Join16410

/-! The common GCH supplier on IU16410's original actual-model semantics. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU16410

/-- Select the constructible class of a model witnessing ConZFC. The two
producers below are proved uniformly on the original carriers, before the
public receiver selects the inner model and its cardinal constants. -/
theorem conZFC_to_consistent_gch :
    IU16410.ConZFC → IU16410.Consistent (fun V : IU16410.ZFCModel.{0} => V.GCH) :=
  gch_from_constructible_bounds Construct.order_producer Construct.Readback.height_producer

end IU16410
