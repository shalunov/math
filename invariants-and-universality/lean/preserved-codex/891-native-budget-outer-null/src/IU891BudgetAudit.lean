import IU891BudgetOuterNull

/-! Named signatures and transitive axiom reports for the scoped results. -/
set_option autoImplicit false
set_option pp.proofs false

#check @IU891.Timed.Budget.preV
#print axioms IU891.Timed.Budget.preV
#check @IU891.Timed.Budget.traceAt
#print axioms IU891.Timed.Budget.traceAt
#check @IU891.Timed.Budget.traceV
#print axioms IU891.Timed.Budget.traceV
#check @IU891.Timed.Budget.cells
#print axioms IU891.Timed.Budget.cells
#check @IU891.Timed.Budget.cell
#print axioms IU891.Timed.Budget.cell
#check @IU891.Timed.Budget.cellsV
#print axioms IU891.Timed.Budget.cellsV
#check @IU891.Timed.Budget.cells_mem
#print axioms IU891.Timed.Budget.cells_mem
#check @IU891.Timed.Budget.cell_mem
#print axioms IU891.Timed.Budget.cell_mem
#check @IU891.Timed.Budget.cells_empty
#print axioms IU891.Timed.Budget.cells_empty
#check @IU891.Timed.Budget.attach_cell
#print axioms IU891.Timed.Budget.attach_cell
#check @IU891.Timed.Budget.pre_iff
#print axioms IU891.Timed.Budget.pre_iff
#check @IU891.Timed.Budget.graph_cell
#print axioms IU891.Timed.Budget.graph_cell
#check @IU891.Timed.Budget.single_mass
#print axioms IU891.Timed.Budget.single_mass
#check @IU891.Timed.Budget.grow
#print axioms IU891.Timed.Budget.grow
#check @IU891.Timed.Budget.index_bound
#print axioms IU891.Timed.Budget.index_bound
#check @IU891.Timed.Budget.liftNat
#print axioms IU891.Timed.Budget.liftNat
#check @IU891.Timed.Budget.plus_readback
#print axioms IU891.Timed.Budget.plus_readback
#check @IU891.Timed.Budget.times_readback
#print axioms IU891.Timed.Budget.times_readback
#check @IU891.Timed.Budget.zero_readback
#print axioms IU891.Timed.Budget.zero_readback
#check @IU891.Timed.Budget.add_cell_bound
#print axioms IU891.Timed.Budget.add_cell_bound
#check @IU891.Timed.Budget.pos_order
#print axioms IU891.Timed.Budget.pos_order
#check @IU891.Timed.Budget.dyadic
#print axioms IU891.Timed.Budget.dyadic
#check @IU891.Timed.Budget.denominator
#print axioms IU891.Timed.Budget.denominator
#check @IU891.Timed.Budget.posD
#print axioms IU891.Timed.Budget.posD
#check @IU891.Timed.Budget.empty_borel
#print axioms IU891.Timed.Budget.empty_borel
#check @IU891.Timed.Budget.count_cells
#print axioms IU891.Timed.Budget.count_cells
#check @IU891.Timed.Budget.stage
#print axioms IU891.Timed.Budget.stage
#check @IU891.Timed.Budget.stage_bound
#print axioms IU891.Timed.Budget.stage_bound
#check @IU891.Timed.native_outer_null
#print axioms IU891.Timed.native_outer_null
#check @IU891.Timed.random_step
#print axioms IU891.Timed.random_step
#check @IU891.Timed.Budget.stageV
#print axioms IU891.Timed.Budget.stageV
#check @IU891.Timed.Budget.stage_mem
#print axioms IU891.Timed.Budget.stage_mem
#check @IU891.Timed.Budget.stage_mono
#print axioms IU891.Timed.Budget.stage_mono
#check @IU891.Timed.Budget.exhaustion
#print axioms IU891.Timed.Budget.exhaustion
#check @IU891.Timed.Budget.cover
#print axioms IU891.Timed.Budget.cover

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.native_outer_null

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.random_step

open IU823FO (Model)
open IU862.Native.Bridge (bits encode)
open IU.SmallTests (OuterNull)
attribute [local instance] IU891.Timed.structureOf

-- Apply the stronger result to the exact first previously printed goal.
#check (show ∀ (M : Model) (_ : IU823FO.AD M) (μ : M.obj), IU822Internal.fairCoin μ →
  ∀ b : M.obj, M.sub b (bits M) →
  IU881.Fair M (fun z => ¬ M.mem (encode z) b) → OuterNull μ b (bits M) M.omega
  from fun M _ => IU891.Timed.native_outer_null M)
