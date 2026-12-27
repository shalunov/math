import WholeSpectrum16412

/-! Semantic cross-check and complete axiom audit of the new declarations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option format.width 140

#check IU16410.internal_omission_and_negatives
#check IU16410.extension_continuum
#check IU16410.Spectrum.spectrum_iff_corollary
#check IU16410.Spectrum.spectrum_iff_discrete
#check IU16410.Spectrum.exact_spectrum_16412
#check IU16410.Spectrum.uniform_exact_16412
#check IU16410.Spectrum.whole_16412
#check IU16410.Spectrum.whole_from_GCH_16412

#print IU16410.Spectrum.onFilter
#print IU16410.GenericPair.Preserves
#print IU16410.ContinuumOmission
#print IU16410.DiscreteOmission
#print IU16410.ExactList
#print IU16410.Avoids
#print IU16410.Spectrum.ExactSpectrum
#print IU16410.Spectrum.ExactAt
#print IU16410.Spectrum.Minimum
#print IU16410.Spectrum.Covers
#print IU16410.HostList
#print IU16410.Embedding
#print IU16410.Hom
#print IU16410.Spectrum.unrestricted
#print IU16410.Prime
#print IU16410.Spectrum.literalGuests
#print IU16410.Spectrum.Derived
#print IU16410.Spectrum.ContainsCommutators
#print IU16410.FiniteSet
#print IU16410.GroupCode.central
#print IU16410.GroupCode.powerOne
#print IU16410.Sets.InfiniteCard
#print IU16410.Sets.Next
#print IU16410.Sets.AtMost
#print IU16410.Sets.Equinum
#print IU16410.OrdinarySubsetNames
#print IU16410.Spectrum.ExactSchedule
#print IU16410.Spectrum.SpectrumMap
#print IU16410.Spectrum.NamedSchedule
#print IU16410.Spectrum.NamedSubset
#print IU16410.Spectrum.Agrees
#print IU16410.Spectrum.AllValues
#print IU16410.Spectrum.TwoValues
#print IU16410.Spectrum.BothBranches
#print IU16410.Spectrum.Attains
#print IU16410.Spectrum.LargeNames

#print axioms IU16410.Spectrum.exact_spectrum_16412
#print axioms IU16410.Spectrum.Attains
#print axioms IU16410.Spectrum.common_attainment
#print axioms IU16410.Spectrum.BothBranches
#print axioms IU16410.Spectrum.both_branches
#print axioms IU16410.Spectrum.ExactSchedule
#print axioms IU16410.Spectrum.uniform_exact_16412
#print axioms IU16410.Spectrum.whole_16412
#print axioms IU16410.Spectrum.whole_from_GCH_16412

run_cmd do
  let env ← Lean.getEnv
  let mut count : Nat := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    let mod := toString m
    let imports := md.imports.toList.map fun i => toString i.module
    IO.println ("MODULE\t" ++ mod ++ "\t" ++ String.intercalate "," imports)
    if m == `WholeSpectrum16412 then
      for d in md.constants do
        if d.isPartial || d.isUnsafe then throwError "non-total {d.name}"
        if let .axiomInfo _ := d then throwError "axiom {d.name}"
        let used ← Lean.collectAxioms d.name
        for a in used do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "unexpected axiom {a} from {d.name}"
        IO.println ("AX\t" ++ toString d.name ++ "\t" ++ String.intercalate "," (used.toList.map toString))
        count := count + 1
    if !mod.contains '.' && !#[`Init, `Qq, `Aesop, `Plausible, `LeanSearchClient].contains m then
      for d in md.constants do
        let deps := d.getUsedConstantsAsSet.toList.map toString
        IO.println ("USES\t" ++ mod ++ "\t" ++ toString d.name ++ "\t" ++ String.intercalate "," deps)
  unless count == 9 do throwError "unexpected number of new constants {count}"
