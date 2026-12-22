module
public import CharbonnelVertical14
public import CapsuleSortKit14
public import CharbonnelUnaryGate14
public import RelativeComponents14
public import StrictEtaleConsumer14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
open Local.Real14.Pfaff Many14 Charbonnel.Cell14

/-- Unconditional uniform cardinality bound for every empty-interior fibre
of every actual quantified EAC principal-log real formula. -/
theorem native_unary : Local.Unary :=
  unary_of_vertical (vertical_of_sortKit positive_sortKit)

/-- Every parent scale, every intrinsic dimension, and finite family-uniform
derivative bounds.  No remaining analytic tameness or atlas premise. -/
theorem native_chartInput : ChartInput := chartInput_iff_unary.mpr native_unary

/-- With all charts and relative components now unconditional, the exact
remaining geometric input is the existence of the prescribed strict windows. -/
theorem native_target_of_windows (w:EAC.ResultI.Normal14.BareWindows) : Target :=
  conditional_of_components native_chartInput Relative.relativeComponents (EAC.ResultI.Normal14.strictGeometry_iff_windows.mpr w)

#print axioms native_unary
#print axioms native_chartInput
#print axioms native_target_of_windows
end EAC.ResultI.Count.HP.Path
end
