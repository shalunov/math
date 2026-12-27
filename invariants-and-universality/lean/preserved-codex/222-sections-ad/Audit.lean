import IU222SectionsAD
open Lean IU823FO IU222FO
set_option autoImplicit false
universe u
#check (IU222FO.sections_of_ad : ∀ M : Model.{u}, AD M → IU222FO.Sections M)
#check (IU222FO.sections_of_ad : ∀ M : Model.{u}, AD M →
  ∀ I J U, CountableIn M I → M.sub J I → Complement M I J U →
    ∀ E, Typical M I (fun r => M.mem r E) ↔
      Typical M J (fun r => Typical M U (fun t => M.mem (splice M I J r t) E)))
section
variable (M : Model.{u}) (ad : AD M) (I J U i H : M.obj)
#check @IU222FO.section_iff M I J U (IU222FO.sections_of_ad M ad)
#check fun s : FiniteSlices M => @IU222FO.delete_row M I J i H s (IU222FO.sections_of_ad M ad)
#check @IU222FO.omitted_row M I J U i (IU222FO.sections_of_ad M ad)
end
#print axioms IU222FO.sections_of_ad
#print axioms IU222FO.Dyadic.sample_null
#print axioms IU222FO.Dyadic.real_sections
#print axioms IU222FO.Dyadic.inner
#print axioms IU222FO.Dyadic.section_event
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdxFor? `IU222FO.sections_of_ad | throwError "absent"
  unless env.header.moduleNames[i.toNat]! == `IU222SectionsAD do throwError "unexpected origin"
  let mut total := 0
  for m in #[`IU222Inner, `IU222Mix, `IU222RealSections, `IU222Compression, `IU222Chunks,
      `IU222Payments, `IU222Pad, `IU222SectionsAD] do
    let some j := env.header.moduleNames.findIdx? (· == m) | throwError "missing module {m}"
    let cs := env.header.moduleData[j]!.constants
    for c in cs do
      let axs ← collectAxioms c.name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{c.name} depends on {ax}"
      IO.println s!"AXIOMS {m} {c.name} {axs}"
    total := total + cs.size
    IO.println s!"OK {m} {cs.size}"
  IO.println s!"STANDARD ONLY {total}"
