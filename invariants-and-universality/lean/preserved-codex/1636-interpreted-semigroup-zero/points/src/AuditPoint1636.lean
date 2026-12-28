import IU1636Point
import Lean.Util.CollectAxioms

#print IU.Model1636.Extension.addr
#print IU.Model1636.Extension.pt
#print IU.Model1636.Extension.pointSet
#print IU.Model1636.Extension.PointModel
#print IU.Model1636.Extension.Presented
#print IU.Model1636.Extension.CodedSemi
#print IU.Model1636.Extension.MapsMul
#print IU.Model1636.Extension.Zeroed
#print IU.Model1636.Extension.ZeroGuest
#print IU.Model1636.Extension.SemiRow
#print IU.Model1636.Extension.Received
#print IU.Model1636.Extension.SemiFamily
#print IU.Model1636.Extension.ZeroCovers
#print IU.Model1636.Extension.ZeroExact
#check @IU.Model1636.Extension.address_exists
#print axioms IU.Model1636.Extension.address_exists
#check @IU.Model1636.Extension.addr_eq
#print axioms IU.Model1636.Extension.addr_eq
#check @IU.Model1636.Extension.local_address
#print axioms IU.Model1636.Extension.local_address
#check @IU.Model1636.Extension.points
#print axioms IU.Model1636.Extension.points
#check @IU.Model1636.Extension.has_point
#print axioms IU.Model1636.Extension.has_point
#check @IU.Model1636.Extension.point_graph
#print axioms IU.Model1636.Extension.point_graph
#check @IU.Model1636.Extension.PointModel.reduct
#print axioms IU.Model1636.Extension.PointModel.reduct
#check @IU.Model1636.Extension.PointModel.small
#print axioms IU.Model1636.Extension.PointModel.small
#check @IU.Model1636.Extension.code_host
#print axioms IU.Model1636.Extension.code_host
#check @IU.Model1636.Extension.CodedSemi.laws
#print axioms IU.Model1636.Extension.CodedSemi.laws
#check @IU.Model1636.Extension.CodedSemi.embedding
#print axioms IU.Model1636.Extension.CodedSemi.embedding
#check @IU.Model1636.Extension.zero_upper
#print axioms IU.Model1636.Extension.zero_upper
#check @IU.Model1636.Extension.choose_row
#print axioms IU.Model1636.Extension.choose_row
#check @IU.Model1636.Extension.choose_receiver
#print axioms IU.Model1636.Extension.choose_receiver
#check @IU.Model1636.Extension.point_zero
#print axioms IU.Model1636.Extension.point_zero
#check @IU.Model1636.Extension.lift_zero_cover
#print axioms IU.Model1636.Extension.lift_zero_cover
#check @IU.Model1636.Extension.zero_shorter
#print axioms IU.Model1636.Extension.zero_shorter
#check @IU.Model1636.Extension.fails_empty
#print axioms IU.Model1636.Extension.fails_empty
#check @IU.Model1636.Extension.zero_exact
#print axioms IU.Model1636.Extension.zero_exact
#check @IU.Model1636.Extension.model_point
#print axioms IU.Model1636.Extension.model_point
#check @IU.Model1636.Extension.successive_point
#print axioms IU.Model1636.Extension.successive_point

open Lean
run_cmd do
  let names := #[`PointAddress1636,
    `PointObjects1636,
    `PointLaws1636,
    `PointHost1636,
    `PointHostLaws1636,
    `PointEmbedding1636,
    `PointFamily1636,
    `PointReceive1636,
    `PointExact1636,
    `IU1636Point]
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
