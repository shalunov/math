import Lean
import IU8101CategoryDetection

open Lean

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mods : List Name := [`IU8101ActualSections, `IU8101Approximation, `IU8101Baire, `IU8101BaireProperty, `IU8101Basis, `IU8101BasisOpen, `IU8101BlockInduction, `IU8101CategoryDetection, `IU8101CategoryHead, `IU8101Classifier, `IU8101ClosedFactors, `IU8101Conditional, `IU8101ContinuationLimit, `IU8101Continue, `IU8101Covers, `IU8101ErgodicJoin, `IU8101Factor, `IU8101FailedFamily, `IU8101Fresh, `IU8101Fusion, `IU8101GoodPrefix, `IU8101GoodStep, `IU8101KuratowskiUlam, `IU8101Local, `IU8101MissedBlocks, `IU8101OneCoordinate, `IU8101OpenRows, `IU8101Opposite, `IU8101Plan, `IU8101Relative, `IU8101RestrictIdeal, `IU8101SectionTests, `IU8101Small, `IU8101Split, `IU8101SplitFactor, `IU8101Subproduct, `IU8101SubproductEvent, `IU8101ThinSections, `IU8101Transition, `IU8101Unbounded, `IU8101Witness]
  IO.println s!"trust {env.header.trustLevel}"
  unless env.header.trustLevel == 0 do throwError "Nonzero trust level"
  for m in mods do
    unless env.header.moduleNames.contains m do throwError "Missing module {m}"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mods.contains mod then
      for c in data.constNames do
        let some info := env.find? c | throwError "Missing {c}"
        if info.isUnsafe then throwError "Unsafe declaration {c}"
        if let .axiomInfo _ := info then throwError "Added axiom {c}"
        let deps ← collectAxioms c
        if !deps.all (allowed.contains ·) then throwError "Unexpected dependencies {c} {deps}"
        IO.println s!"checked\t{mod}\t{c}\t{String.intercalate "," (deps.toList.map toString)}"
        IO.println s!"direct\t{c}\t{String.intercalate "," (info.getUsedConstantsAsSet.toList.map toString)}"


#print IU8101.FO.Metric
#print IU8101.FO.Polish
#print IU8101.FO.Codes
#print IU8101.FO.CBER
#print IU8101.FO.Family
#print IU8101.FO.Q
#print IU8101.FO.q
#print IU8101.FO.Part
#print IU8101.FO.ProductSpace.Valid
#print IU8101.FO.ProductSpace.Y
#print IU8101.FO.ProductSpace.Ball
#print IU8101.FO.ProductSpace.Open
#print IU8101.FO.ProductSpace.Thin
#print IU8101.FO.ProductSpace.Dense
#print IU8101.FO.ProductSpace.Small
#print IU8101.FO.ProductSpace.Local
#print IU8101.FO.ProductSpace.BP
#print IU8101.FO.ProductSpace.Mark
#print IU8101.FO.ProductSpace.Classified
#print IU8101.FO.FactorSmall
#print IU8101.FO.FactorErgodic
#print IU8101.FO.Category.TailErgodic
#print IU8101.FO.Category.HeadBorel
#print IU8101.FO.Category.Cylinder
#print IU8101.FO.Category.Covered
#print IU8101.FO.Category.AllCovered
#print IU8101.FO.Category.Lift
#print IU8101.FO.Category.Measurable
#print IU8101.FO.Category.Agrees
#print IU8101.FO.Category.AllSides
#print IU8101.FO.Category.RelativeSmall
#check IU8101.FO.ProductSpace.Valid.numbered
#print axioms IU8101.FO.ProductSpace.Valid.numbered
#check IU8101.FO.ProductSpace.Dense.fuse
#print axioms IU8101.FO.ProductSpace.Dense.fuse
#check IU8101.FO.ProductSpace.Valid.baire
#print axioms IU8101.FO.ProductSpace.Valid.baire
#check IU8101.FO.ProductSpace.small_cover
#print axioms IU8101.FO.ProductSpace.small_cover
#check IU8101.FO.ProductSpace.BP.approximate
#print axioms IU8101.FO.ProductSpace.BP.approximate
#check IU8101.FO.ProductSpace.bp_of_approx
#print axioms IU8101.FO.ProductSpace.bp_of_approx
#check IU8101.FO.ProductSpace.small_countable
#print axioms IU8101.FO.ProductSpace.small_countable
#check IU8101.FO.ProductSpace.borel_bp
#print axioms IU8101.FO.ProductSpace.borel_bp
#check IU8101.FO.ProductSpace.Divides.classify
#print axioms IU8101.FO.ProductSpace.Divides.classify
#check IU8101.FO.ProductSpace.Divides.mark_table
#print axioms IU8101.FO.ProductSpace.Divides.mark_table
#check IU8101.FO.ProductSpace.Divides.ku_bp
#print axioms IU8101.FO.ProductSpace.Divides.ku_bp
#check IU8101.FO.ProductSpace.Divides.kuratowski_ulam
#print axioms IU8101.FO.ProductSpace.Divides.kuratowski_ulam
#check IU8101.FO.sectionAt_ku
#print axioms IU8101.FO.sectionAt_ku
#check IU8101.FO.prefix_ku
#print axioms IU8101.FO.prefix_ku
#check IU8101.FO.block_ku
#print axioms IU8101.FO.block_ku
#check IU8101.FO.ProductSpace.Valid.finite_ergodic
#print axioms IU8101.FO.ProductSpace.Valid.finite_ergodic
#check IU8101.FO.ProductSpace.Ergodic.saturate
#print axioms IU8101.FO.ProductSpace.Ergodic.saturate
#check IU8101.FO.Category.failed_cylinder
#print axioms IU8101.FO.Category.failed_cylinder
#check IU8101.FO.Category.failed_tail
#print axioms IU8101.FO.Category.failed_tail
#check IU8101.FO.Category.continue_prefix
#print axioms IU8101.FO.Category.continue_prefix
#check IU8101.FO.Category.witness
#print axioms IU8101.FO.Category.witness
#check IU8101.FO.Category.opposite
#print axioms IU8101.FO.Category.opposite
#check IU8101.FO.Category.two_sided
#print axioms IU8101.FO.Category.two_sided
#check IU8101.FO.Category.category_positive
#print axioms IU8101.FO.Category.category_positive
#check IU8101.FO.Category.unbounded
#print axioms IU8101.FO.Category.unbounded
#check IU8101.FO.Category.fresh
#print axioms IU8101.FO.Category.fresh
#check IU8101.FO.Category.restrict_open
#print axioms IU8101.FO.Category.restrict_open
#check IU8101.FO.Category.projection_open
#print axioms IU8101.FO.Category.projection_open
#check IU8101.FO.Category.Restriction.relative
#print axioms IU8101.FO.Category.Restriction.relative
#check IU8101.FO.Category.Restriction.relative_baire
#print axioms IU8101.FO.Category.Restriction.relative_baire
#check IU8101.FO.Category.Restriction.relative_cylinder
#print axioms IU8101.FO.Category.Restriction.relative_cylinder
#check IU8101.FO.Category.Restriction.comeager
#print axioms IU8101.FO.Category.Restriction.comeager
#check IU8101.FO.Category.Restriction.obstruction
#print axioms IU8101.FO.Category.Restriction.obstruction
#check IU8101.FO.Category.category_negative
#print axioms IU8101.FO.Category.category_negative
#check IU8101.FO.Category.category_finite_detection
#print axioms IU8101.FO.Category.category_finite_detection
