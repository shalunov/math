import S4104Carrier
import IU4102BandRecoding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

namespace IU4104.Successive
universe u
attribute [local instance] IU4101Fusion.instMem

/-- Recover the original diagram and its allocation on the exact carrier
of the common class map. The basis is the original P.O, and J is the
raw relation vector. No changes of carrier or choice of a second plan. -/
theorem settingHardware {M : IU823FO.Model.{u}} (s : IU4101Fusion.Setting M) :
    IU4104.Successive.Hardware M.omega s.P.a s.P.X s.P.O s.J s.B s.E := by
  obtain ⟨A₀,G₀,K,Z,F,Y,q,d⟩ := s.diagram
  obtain ⟨_,hj,v⟩ := s.P.hw.1.1
  have zw : M.mem s.z M.omega := (IU4103.emptyEq s.P.H v s.zero) ▸ hj
  exact ⟨s.L,s.C,s.Q,s.W,s.T,A₀,G₀,K,Z,F,Y,q,s.z,s.trees.ladders,
    s.tower,zw,s.zero,s.allocation,d⟩

/-- Invariants and Universality, §4.10.4 (tf:adsuccessive).
The common recoding is produced before choosing the requested tower,
the ordinal of observations, or the observations themselves. The
paired theorem projects the actual common class recoding on this s. -/
theorem successiveObservations (V : Type u) [Membership V V] : Printed V := by
  apply joinPairedProducer
  intro H w a hw ad ha pa cnt
  let M := IU4101ModelInlet.ofZF H hw
  obtain ⟨s,eq⟩ := IU4101Chart.setting_exists (M := M) H hw ad ha pa cnt
  rw [← eq]
  exact ⟨s.P.X,s.P.O,s.J,s.B,s.E,settingHardware s,IU4102Physical.pairRecoding s ad⟩

end IU4104.Successive
