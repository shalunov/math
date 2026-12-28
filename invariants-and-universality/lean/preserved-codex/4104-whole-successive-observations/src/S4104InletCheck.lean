import S4104Carrier
import IU4102BandRecoding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.universes true
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

universe u
attribute [local instance] IU4101Fusion.instMem
variable {M : IU823FO.Model.{u}} (s : IU4101Fusion.Setting M) (ad : IU4102.AD M.omega)

#check IU4101ModelInlet.ofZF
#check IU4101Chart.setting_exists
#check IU4101Fusion.Setting.diagram
#check IU4101Fusion.Setting.trees
#check IU4101Fusion.Setting.tower
#check IU4101Fusion.Setting.allocation
#check IU4104.Successive.joinPairedProducer
#print IU4104.Successive.Hardware
#check (IU4102Physical.classRecoding s ad :
  IU4102Physical.ClassRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E)
#check (IU4102Physical.pairRecoding s ad :
  IU4102.Native.PairRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E)
#print IU4102Physical.ClassRecoding
#print IU4102.Native.PairRecoding
#print IU4102Physical.classRecoding
#print IU4102Physical.pairRecoding
#print axioms IU4101ModelInlet.ofZF
#print axioms IU4101Chart.setting_exists
#print axioms IU4102Physical.classRecoding
#print axioms IU4102Physical.pairRecoding
#print axioms IU4104.Successive.joinPairedProducer
