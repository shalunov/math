import IU874Printed

open Lean
open IU16410 IU823FO
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

-- The list convention includes every internal initial segment and length zero.
section
universe u
variable (M : Model.{u})

example (n : N M) : IU222FO.FiniteIn M n.v := by
  obtain ⟨s,hs⟩ := seq_exists M (f:=fun i => i.v) (by fo)
  refine ⟨n,s,fun z => ?_⟩
  constructor
  · intro h
    exact ⟨⟨z,IU222FO.ord_sub n z h⟩,h,hs _⟩
  · rintro ⟨i,h,e⟩
    rw [← e,hs i]
    exact h

example : IU222FO.FiniteIn M M.empty := IU222FO.empty_fin M

example (ad : AD M) (I G a : M.obj) (fi : IU222FO.FiniteIn M I)
    (ha : IU222FO.Rows M I a) :
    IU224.UF M (IU224.orbits M I G) (Joined224.law M I G a) :=
  Joined224.orbit_ultrafilter ad (IU222FO.finite_countable fi) ha G

end

run_cmd do
  let env ← getEnv
  for (n, mod) in [(``IU823FO.Model, `IU823Sem),
      (``IU823FO.AD, `IU823Sem), (``IU823FO.TLe, `IU823Sem),
      (``IU222FO.FiniteIn, `IU222List), (``IU222FO.Rows, `IU222Rows),
      (``IU222FO.finite_countable, `IU222Cap),
      (``IU224.UF, `Trace224), (``IU224.Action, `Actions224),
      (``IU224.Preserves, `Placement224), (``IU224.Maps, `Samples224),
      (``IU224.orbits, `Actions224), (``IU224.push, `Law224),
      (``IU224.tensor, `Law224), (``Joined224.law, `OrbitJoin224),
      (``Joined224.orbit_ultrafilter, `FairModel224),
      (``Joined224.CompactOn, `CompactModel224),
      (``IU222FO.support_of_ad, `IU222Printed),
      (``Joined224.physical_matching_iff, `Matching224),
      (``Joined224.physical_matching_of_ad, `IU224Printed),
      (``Joined224.matching_of_ad, `IU224Printed),
      (``Joined224.printed_matching_2_2_4, `IU224Printed),
      (``IU874Finite.finite_subcover, `IU874FiniteCover),
      (``IU874Finite.finite_fiber, `IU874FiniteCover),
      (``IU874Finite.finite_power, `IU874FiniteAction),
      (``IU874Finite.finite_action, `IU874FiniteAction),
      (``IU874Finite.compact_of_finite_group, `IU874Compact),
      (``IU874Finite.compact_of_finite_positions, `IU874Compact),
      (``IU874Finite.printed_matching_8_7_4, `IU874Printed)] do
    let some idx := env.getModuleIdxFor? n | throwError "No origin for {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Unexpected module for {n}"
    logInfo m!"Origin {n} in {mod}"
  for (n, deps) in [(``Joined224.physical_matching_of_ad,
        [``IU222FO.support_of_ad, ``Joined224.physical_matching_iff]),
      (``Joined224.matching_of_ad, [``Joined224.physical_matching_of_ad, ``Joined224.orbit_iff]),
      (``Joined224.printed_matching_2_2_4, [``Joined224.matching_of_ad, ``Joined224.mask_twice]),
      (``IU874Finite.finite_subcover, [``IU823FO.D.ind, ``IU823FO.seq_exists]),
      (``IU874Finite.finite_fiber, [``IU222FO.fin_sub]),
      (``IU874Finite.finite_power, [``IU222FO.fin_image, ``IU222FO.prefix_finite]),
      (``IU874Finite.finite_action, [``IU874Finite.finite_power, ``IU222FO.fin_sub]),
      (``IU874Finite.compact_of_finite_group, [``IU874Finite.finite_subcover]),
      (``IU874Finite.compact_of_finite_positions,
        [``IU874Finite.finite_action, ``IU874Finite.compact_of_finite_group]),
      (``IU874Finite.printed_matching_8_7_4, [``Joined224.printed_matching_2_2_4,
        ``IU222FO.finite_countable, ``IU874Finite.finite_fiber, ``IU874Finite.compact_of_finite_positions])] do
    let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
    for dep in deps do
      unless thm.value.getUsedConstants.contains dep do
        throwError "Missing direct dependency {dep} of {n}"
      logInfo m!"Direct reference {n} to {dep}"
  for mod in [`IU874FiniteCover, `IU874FiniteAction, `IU874Compact, `IU874Printed] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing module {mod}"
    for decl in env.header.moduleData[idx]!.constants do
      let axs ← collectAxioms decl.name
      for ax in axs do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} of {decl.name}"
      logInfo m!"Transitive axiom check passed for {decl.name} in {mod}"

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.proofs false
set_option pp.maxSteps 1000000

#print IU823FO.AD
#print IU823FO.TLe
#print IU222FO.Rows
#print IU224.Maps
#print IU224.Preserves
#print IU224.orbits
#print IU224.tensor
#print IU224.push
#print Joined224.law
#check @Joined224.orbit_ultrafilter
#check @Joined224.printed_matching_2_2_4
#check @IU874Finite.printed_matching_8_7_4
#print axioms Joined224.orbit_ultrafilter
#print axioms Joined224.printed_matching_2_2_4
#print axioms IU874Finite.finite_subcover
#print axioms IU874Finite.finite_fiber
#print axioms IU874Finite.finite_power
#print axioms IU874Finite.finite_action
#print axioms IU874Finite.compact_of_finite_group
#print axioms IU874Finite.compact_of_finite_positions
#print axioms IU874Finite.printed_matching_8_7_4
