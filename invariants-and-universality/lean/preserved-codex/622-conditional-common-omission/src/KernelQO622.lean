import Lean
import QOEndpoint
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

set_option maxHeartbeats 15000000
open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let names := [`IU622Bind.Iso.inj,
    `IU622Bind.Iso.onto,
    `IU622Bind.Iso.le,
    `IU622Bind.Iso.change_bound,
    `IU622Bind.Iso.of_bij,
    `IU622Bind.Iso.image_mem,
    `IU622Bind.Iso.image_sub,
    `IU622Bind.Iso.image_inv,
    `IU622Bind.Iso.image_of_iff,
    `IU622Bind.Iso.image_graph,
    `IU622Bind.Iso.powers,
    `IU622Bind.Iso.cut,
    `IU622Bind.Iso.tagged,
    `IU622Bind.Iso.product,
    `IU622Bind.Iso.tags_iff,
    `IU622Bind.square_rows,
    `IU622Bind.conjugacy,
    `IU622Bind.graph_sub,
    `IU622Bind.Conj.point,
    `IU622Bind.Conj.row_class,
    `IU622Bind.Conj.rows,
    `IU622Bind.image_set,
    `IU622Bind.select_iff,
    `IU622Bind.Conj.row_image,
    `IU622Bind.Conj.row_iso,
    `IU622Bind.Conj.classify_iff,
    `IU622Bind.Conj.family_sub,
    `IU622Bind.Conj.family_iso,
    `IU622Bind.Conj.selector_iff,
    `IU622Bind.Conj.avoids_iff,
    `IU622Bind.Conj.inverse_class,
    `IU622Bind.Conj.total,
    `IU622Bind.Conj.restricted,
    `IU622Bind.Conj.totals,
    `IU622Bind.Conj.inverse_image,
    `IU622Bind.Conj.perfect_iff,
    `IU622Bind.product_at,
    `IU622Bind.Conj.all_iff,
    `IU622Bind.Conj.moving_iff,
    `IU622Bind.four_iff_moving,
    `IU622Bind.any_to_moving,
    `IU622Bind.Expansion.displayed,
    `IU622Bind.Expansion.rigid,
    `IU622Bind.Expansion.unique,
    `IU622Bind.Expansion.label_exists,
    `IU622Bind.Expansion.coded_def,
    `IU622Bind.Expansion.omega_one,
    `IU622Bind.Expansion.interpreted,
    `IU622Bind.Expansion.perfect_same,
    `IU622Bind.Expansion.all_same,
    `IU622Bind.Expansion.five_same,
    `IU622Bind.selector_moves,
    `IU622Bind.perfect_moves,
    `IU622Bind.direct_moves,
    `IU622Bind.positive_moves,
    `IU622Bind.selector_sizes,
    `IU622Bind.meeting,
    `IU622Bind.qomit_joint_verified,
    `IU622Bind.qomit_single_verified,
    `IU622Bind.qomit_joint_conditional,
    `IU622Bind.printed_qomit_6_2_2_of_hcForward]
  for n in names do
    let some (.thmInfo v) := env.find? n | throwError "unresolved theorem {n}"
    if v.type.hasSorry || v.value.hasSorry then throwError "placeholder in {n}"
    let fresh := n ++ `checkedQO622
    if env.contains fresh then throwError "name already used {fresh}"
    match env.toKernelEnv.addDecl opts (.thmDecl {v with name := fresh}) with
    | .error _ => throwError "kernel rejected {n}"
    | .ok _ => logInfo m!"PASS {n}"
