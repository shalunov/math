module
import Frontier13
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Path
#print Target
#print Family
#print DimLE
#print Geo.UnitCharts
#print Geo.JetBound
#print Geo.Profile
#print Local.Unary
#print Local.Parametrizes
#print Uniform.Test
#print Uniform.Scalar
#check Uniform.scalar_false
#print Uniform.Pack
#print Uniform.clock
#print Uniform.cost
#check Uniform.regular
#check Uniform.partition
#check Uniform.forward
#check Uniform.dominates
#check Uniform.walk_lip
#check Uniform.uniform_curves
#check Uniform.family_pack
#check Uniform.uniform_jets
#print Uniform.OnBox
#check Uniform.semialgebraic
#check Uniform.scaled_semialgebraic
#check Uniform.carrier_images
#check Uniform.curve_cuts
#check Uniform.unit_of_unary
#check Uniform.curve_equivalence
#check Uniform.unary_of_two
#print ChartInput
#print Charts
#print HigherInput
#check unary13
#check charts13
#check parent12
#check parent13
#check conditional13
example : ChartInput ↔ HigherInput := charts13
example (h : HigherInput) : ¬Geo.Parent9 := parent13 h
