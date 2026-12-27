import IU1077RouteReadback
import Mathlib.Topology.Algebra.Ring.Real
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence.Sewing
#check @Pattern.route_sequence
#check @Pattern.surviving_chains
#print Pattern.passEnds
#print Pattern.OnPiece
#print Pattern.OnArc
#print Pattern.spokePoint
#check @Pattern.image_mem
#check @Pattern.no_survivors
#check @ContinuousOn.union_of_isClosed
#check @ContinuousOn.congr
#check @Continuous.prodMk
#check @isClosed_Icc
#check @Continuous.mul
#check @Continuous.sub
#check @Set.mem_iUnion
#check @Finset.set_biUnion_insert
#check @mul_right_cancel₀
#check @Nat.cast_le
