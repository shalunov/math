import IU4102InitialPair
import IU4102AllInsertions
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102Physical
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101Fusion
open IU4102.Native
universe u
attribute [local instance] IU4101Fusion.instMem
variable {M : Model.{u}}

/-- The joint matcher is now constructed for the actual prepared pair,
including the shared rows and both continuations, at every split. -/
theorem splitService (s : Setting M) (ad : IU4102.AD M.omega) : SplitService s := by
  intro h D₀ act key g d₀ d₁ pair priv I z o e N₀ p num bank chart
  exact ⟨initialPair g h ad act pair num bank chart,
    allInsertions h g ad act key pair priv⟩

/-- One injection on the actual quotient induced by one Borel self-map.
It realizes all prefix cuts and observer kernels on the fixed carrier. -/
theorem classRecoding (s : Setting M) (ad : IU4102.AD M.omega) :
    ClassRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E :=
  (splitService s ad).classes s ad

/-- Original-basis recoding with the same ordinal vector for every pair. -/
theorem pairRecoding (s : Setting M) (ad : IU4102.AD M.omega) :
    PairRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E :=
  (classRecoding s ad).pair

#print axioms splitService
#print axioms classRecoding
#print axioms pairRecoding
end IU4102Physical
