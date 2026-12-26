import Jump1645
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option pp.universes false
set_option pp.proofs false

#check IU1631.exactTransfer
#check InvariantsUniversality.UnequalAxes.unequal_axes
#check IU.Root.Packing.requestBits_test
#check IU.Root.Packing.weak_array_to_bits
#check IU1645.decoderSpectrum
#check IU1645.jump_of_algebra
#print IU1645.GCH
#print IU1645.host
#print IU1645.DecoderResult
#print IU1645.Decoders
#print IU1645.Simultaneous
#print IU1645.CohenFacts
#print IU1645.Continuum
#print IU1645.Jump
#print IU1645.AtValue
#print IU1645.Law
#print IU1645.Problem.Exact
#print IU1645.Problem.Cover
#print IU1645.Problem.Coding
#print IU1645.AlgebraProducer
#print IU1645.AlgebraConstructions
#print IU1645.GroupTests
#print IU1645.TensorTests
#print axioms IU1631.exactTransfer
#print axioms IU1645.cohenFacts
#print axioms IU1645.weakGround
#print axioms IU1645.groundFixed
#print axioms IU1645.countablePacking
#print axioms IU1645.testCoding
#print axioms IU1645.simultaneous
#print axioms IU1645.groupUpper
#print axioms IU1645.tensorUpper
#print axioms IU1645.decoderSpectrum
#print axioms IU1645.jump_of_algebra

open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  for (n, _) in env.constants do
    if (`IU1645).isPrefixOf n then
      names := names.push n
  for n in names.qsort Name.lt do
    let ax ← collectAxioms n
    for a in ax do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {n}"
  logInfo m!"Checked {names.size} declarations under IU1645."
