import IU1636Upper
import Lean.Util.CollectAxioms

#print IU.Model1636.Extension.Quad
#print IU.Model1636.Extension.Binary
#print IU.Model1636.Extension.App
#print IU.Model1636.Extension.Mark
#print IU.Model1636.Extension.Record
#print IU.Model1636.Extension.HasTriple
#print IU.Model1636.Extension.Copies
#print IU.Model1636.Extension.PreservesOp
#print IU.Model1636.Extension.SmallReduct
#print IU.Model1636.Extension.HostAt
#print IU.Model1636.Extension.ReductCover
#print IU.Model1636.Extension.UpperBound
#print IU.Model1636.Extension.Eval3
#print IU.Model1636.Extension.Identity3
#print IU.Model1636.Extension.SemigroupReduct
#print IU.Model1636.Extension.GroupAt
#print IU.Model1636.Extension.GroupReduct
#print IU.Model1636.Extension.LieReduct
#print IU.Model1636.Extension.FullCover
#print IU.Model1636.Extension.ThreeCovers
#check @IU.Model1636.Extension.power_transport
#print axioms IU.Model1636.Extension.power_transport
#check @IU.Model1636.Extension.prod_transport
#print axioms IU.Model1636.Extension.prod_transport
#check @IU.Model1636.Extension.quadruples
#print axioms IU.Model1636.Extension.quadruples
#check @IU.Model1636.Extension.records_size
#print axioms IU.Model1636.Extension.records_size
#check @IU.Model1636.Extension.real_records
#print axioms IU.Model1636.Extension.real_records
#check @IU.Model1636.Extension.record_exists
#print axioms IU.Model1636.Extension.record_exists
#check @IU.Model1636.Extension.same_record
#print axioms IU.Model1636.Extension.same_record
#check @IU.Model1636.Extension.matching
#print axioms IU.Model1636.Extension.matching
#check @IU.Model1636.Extension.transfer_op
#print axioms IU.Model1636.Extension.transfer_op
#check @IU.Model1636.Extension.count_reducts
#print axioms IU.Model1636.Extension.count_reducts
#check @IU.Model1636.Extension.Eval3.unique
#print axioms IU.Model1636.Extension.Eval3.unique
#check @IU.Model1636.Extension.Eval3.total
#print axioms IU.Model1636.Extension.Eval3.total
#check @IU.Model1636.Extension.ambient_upper
#print axioms IU.Model1636.Extension.ambient_upper
#check @IU.Model1636.Extension.point_reducts
#print axioms IU.Model1636.Extension.point_reducts
#check @IU.Model1636.Extension.UpperBound.full
#print axioms IU.Model1636.Extension.UpperBound.full
#check @IU.Model1636.Extension.three_covers
#print axioms IU.Model1636.Extension.three_covers
#check @IU.Model1636.Extension.small_iff
#print axioms IU.Model1636.Extension.small_iff
#check @IU.Model1636.Extension.model_upper
#print axioms IU.Model1636.Extension.model_upper
#check @IU.Model1636.Extension.successive_upper
#print axioms IU.Model1636.Extension.successive_upper

open Lean
run_cmd do
  let names := #[`CostPower1636,
    `CostRecords1636,
    `CostTransfer1636,
    `CostFamily1636,
    `CostIdentities1636,
    `CostLaws1636,
    `CostPoint1636,
    `CostFull1636,
    `IU1636Upper]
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
