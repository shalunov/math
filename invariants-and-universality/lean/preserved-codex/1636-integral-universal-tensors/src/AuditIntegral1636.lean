import IntegralGeneric1636
import Lean.Util.CollectAxioms
open Lean IU.Model1636 IU.Model1636.Integral
#check @Mixed.successive_mixed
#check @Mixed.Absorbs.tail_of_short
#check @Steps.ordinary_hosts
#print Coexistence
#print Steps.ModelData
#print Mixed.Calculation
#print IU1645.TensorName.Laws
#print IU1645.TensorName.embeds
#print IU1645.Problem.Cover
#print IU1645.Problem.Exact
#print Stage
#print Exhaustion
#print Code
#print host
#print Short
#print Realized
#check @Sec.torsion_basis
#check @Sec.exhaust
#check @Stage.faithful
#check @Stage.compare
#check @Exhaustion.embedding
#check @Cells.product_bi
#check @fit
#check @laws
#check @every
#check @Integral.minimum
#check @short
#check @successive_integral
#check @product_collision
#check @no_natural_readout
#check @missed_open
#print axioms Mixed.successive_mixed
#print axioms Mixed.Absorbs.tail_of_short
#print axioms Sec.exhaust
#print axioms every
#print axioms Integral.minimum
#print axioms short
#print axioms successive_integral
#print axioms product_collision
#print axioms no_natural_readout
#print axioms missed_open

run_cmd do
  let names := #[`LocalSections1636,
    `IntegralSpan1636,
    `IntegralOrder1636,
    `IntegralDivisors1636,
    `IntegralPure1636,
    `IntegralBounded1636,
    `IntegralKernel1636,
    `IntegralFree1636,
    `IntegralPivot1636,
    `IntegralEchelon1636,
    `IntegralSum1636,
    `IntegralStages1636,
    `IntegralSpace1636,
    `IntegralIndex1636,
    `IntegralBlock1636,
    `IntegralEntry1636,
    `IntegralStream1636,
    `IntegralCode1636,
    `IntegralRoster1636,
    `IntegralLinear1636,
    `IntegralBilinear1636,
    `IntegralDecoder1636,
    `IntegralFit1636,
    `IntegralTensor1636,
    `IntegralUniversal1636,
    `IU1636Integral,
    `IntegralTransport1636,
    `IntegralGeneric1636]
  let env ← getEnv
  let mut files : Nat := 0
  let mut consts : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless names.contains m do continue
    files := files + 1
    if d.constNames.isEmpty then throwError "Empty module {m}"
    for c in d.constNames.qsort Name.lt do
      unless env.contains c do throwError "No declaration for {c}"
      let axs ← collectAxioms c
      IO.println s!"{m}\t{c}\t{axs}"
      for a in axs do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {c}"
      consts := consts + 1
  unless files == names.size do throwError "Wrong module count {files}"
  IO.println s!"Checked {consts} declarations in {files} new modules."
