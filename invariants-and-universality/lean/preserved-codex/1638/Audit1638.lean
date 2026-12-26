import Cohen1638
import Lean.Util.FoldConsts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Cardinal IU1637Cohen IU.Root.Packing EastonGround
universe u

/-- Consumer check at the printed bounds and the normal two palettes. -/
example (lam κ θ : Cardinal.{u}) (hl : ℵ₀ < lam) (hlk : lam ≤ κ) (hkt : κ ≤ θ)
    (hpow : κ ^ ℵ₀ = κ) (r : ℕ) (hr : 2 ≤ r) :
    IU1638.WU (⊤ : PosetRO (AddPoset ℵ₀ θ)) r lam κ 2 =
      IU1638.WU (⊤ : PosetRO (AddPoset ℵ₀ θ)) r lam κ κ ∧
    IU1638.WU (⊤ : PosetRO (AddPoset ℵ₀ θ)) r lam κ κ =
      max (ArrayNumber 2 lam κ (Slot κ)) (IU1637.cover θ κ lam) :=
  IU1638.cohen_top hl hlk hkt hpow r hr

#check IU1638.cohen
#print IU1638.cohen
#check IU1638.cohen_top
#check IU1638.cohen_families
#print IU1638.WfamilyTruth
#print IU1638.WfamilyCovers
#check IU1638.Wfamily_eq_list
#check IU1638.WU_eq_family
#print IU1638.WU
#print IU1638.WBudget
#print IU1638.Wcovers
#print IU1638.Wwitness
#print IU1638.WleastTruth
#print IU1638.WatLength
#print IU1638.WlistTruth
#print IU1637.cover
#print IU.Root.Packing.ArrayNumber
#print IU.Root.Packing.ArrayReceives
#check IU1638.native_cover_lower
#check IU1638.ground_lower
#check IU1638.upper_add
#check IU1638.spectrum_of_addLower
#check IU1638.budget_iff_WlistTruth

-- Check actual proof-term references through the new source modules.
open Lean in
run_cmd do
  let env ← getEnv
  let mut found : NameSet := {}
  let mut todo : List Name := [`IU1638.cohen]
  for _ in [:10000] do
    let n :: t := todo | break
    todo := t
    if !found.contains n then
      found := found.insert n
      if (`IU1638).isPrefixOf n then
        let some info := env.find? n | throwError "missing {n}"
        for z in info.getUsedConstantsAsSet do
          todo := z :: todo
  for n in [`IU1631.exactTransfer, `IU1637.omitted_coordinate_and_add,
      `IU1637.add_fixed_ground_cover, `IU1637Cohen.support_of_cc,
      `IU.Root.Packing.arity_reduce_largest, `IU1638.host_decoder, `IU1638.packTrace,
      `IU1638.budget_iff_WBudget, `IU1638.WleastTruth_of_spectrum] do
    unless found.contains n do throwError "missing dependency {n}"
    logInfo m!"IU1638.cohen uses {n}"

#print axioms IU1631.exactTransfer
#print axioms IU1637.omitted_coordinate_and_add
#print axioms IU1637.add_fixed_ground_cover
#print axioms IU1637Cohen.support_of_cc
#print axioms IU.Root.Packing.arity_reduce_largest
#print axioms IU1638.RO
#print axioms IU1638.AddRO
#print axioms IU1638.Named
#print axioms IU1638.Labels
#print axioms IU1638.Reads
#print axioms IU1638.Covers
#print axioms IU1638.Budget
#print axioms IU1638.U
#print axioms IU1638.CoverBudget
#print axioms IU1638.C
#print axioms IU1638.price
#print axioms IU1638.Omission
#print axioms IU1638.Spectrum
#print axioms IU1638.cohenCC
#print axioms IU1638.retained_cc
#print axioms IU1638.retained_coords_le
#print axioms IU1638.retained_le
#print axioms IU1638.retainedTruth
#print axioms IU1638.retainedTruth_at
#print axioms IU1638.retainedIndex
#print axioms IU1638.retainedIndex_injective
#print axioms IU1638.retained_transfer
#print axioms IU1638.names_le
#print axioms IU1638.recolorIndex
#print axioms IU1638.recolorIndex_injective
#print axioms IU1638.names_le_of_mk
#print axioms IU1638.names_nonempty
#print axioms IU1638.reserve
#print axioms IU1638.completionIso
#print axioms IU1638.completionIso_at
#print axioms IU1638.completionIso_condition
#print axioms IU1638.move
#print axioms IU1638.moveRO
#print axioms IU1638.moveRO_condition
#print axioms IU1638.move_retains
#print axioms IU1638.moveRO_support
#print axioms IU1638.move_fix
#print axioms IU1638.moveRO_fix
#print axioms IU1638.word_eq_of_bits
#print axioms IU1638.shift
#print axioms IU1638.shift_piece
#print axioms IU1638.shift_inverse
#print axioms IU1638.reads_iso
#print axioms IU1638.covers_iso
#print axioms IU1638.budget_shift
#print axioms IU1638.budget_iso
#print axioms IU1638.decide_finite
#print axioms IU1638.tuple_total
#print axioms IU1638.bundle_labels
#print axioms IU1638.reduce_arity
#print axioms IU1638.reduce_palette
#print axioms IU1638.reduce_binary
#print axioms IU1638.asGraph
#print axioms IU1638.asGraph_typed
#print axioms IU1638.asGraph_at
#print axioms IU1638.asGraph_cell
#print axioms IU1638.named_of_typed
#print axioms IU1638.labelGraph
#print axioms IU1638.labelGraph_typed
#print axioms IU1638.labelGraph_at
#print axioms IU1638.labels_of_typed
#print axioms IU1638.tuple_name_total
#print axioms IU1638.reads_iff_beq
#print axioms IU1638.bitSlotEquiv
#print axioms IU1638.budget_relabel
#print axioms IU1638.budget_bits_iff
#print axioms IU1638.U_bits_eq
#print axioms IU1638.Wwitness
#print axioms IU1638.Wcovers
#print axioms IU1638.WBudget
#print axioms IU1638.reads_iff_Wwitness
#print axioms IU1638.budget_iff_WBudget
#print axioms IU1638.tuple_typed_total
#print axioms IU1638.WU
#print axioms IU1638.U_eq_WU
#print axioms IU1638.U_bits_eq_WU
#print axioms IU1638.Wcovers_reindex
#print axioms IU1638.Wcovers_congr
#print axioms IU1638.Wcovers_pad
#print axioms IU1638.WlistTruth
#print axioms IU1638.budget_iff_WlistTruth
#print axioms IU1638.WatLength
#print axioms IU1638.WatLength_congr
#print axioms IU1638.WatLength_checked
#print axioms IU1638.WleastTruth
#print axioms IU1638.WleastTruth_top
#print axioms IU1638.WleastTruth_of_spectrum
#print axioms IU1638.BitTable
#print axioms IU1638.Lab
#print axioms IU1638.Trace
#print axioms IU1638.map_support
#print axioms IU1638.move_trace
#print axioms IU1638.packTrace
#print axioms IU1638.C_eq_cover
#print axioms IU1638.C_attained
#print axioms IU1638.price_gap
#print axioms IU1638.named_support
#print axioms IU1638.word_cover
#print axioms IU1638.reads_ground_labels
#print axioms IU1638.upper
#print axioms IU1638.yes
#print axioms IU1638.no
#print axioms IU1638.binaryName
#print axioms IU1638.host
#print axioms IU1638.below_condition
#print axioms IU1638.pairDecisions
#print axioms IU1638.ask
#print axioms IU1638.Trace.compare
#print axioms IU1638.Place
#print axioms IU1638.LabelOn
#print axioms IU1638.Row
#print axioms IU1638.Column
#print axioms IU1638.coding
#print axioms IU1638.Hit
#print axioms IU1638.unique_hit
#print axioms IU1638.decode
#print axioms IU1638.decode_hit
#print axioms IU1638.host_decoder
#print axioms IU1638.ground_lower
#print axioms IU1638.asLabels
#print axioms IU1638.asTable
#print axioms IU1638.matches_of_reads
#print axioms IU1638.native_covers
#print axioms IU1638.native_cover_lower
#print axioms IU1638.standard
#print axioms IU1638.price_preserved
#print axioms IU1638.add_restrict
#print axioms IU1638.supported_back
#print axioms IU1638.lower_of_addLower
#print axioms IU1638.upper_add
#print axioms IU1638.spectrum_of_addLower
#print axioms IU1638.CohenSpectrum
#print axioms IU1638.cohen_of_addLower
#print axioms IU1638.Wrun
#print axioms IU1638.WfamilyCovers
#print axioms IU1638.WfamilyTruth
#print axioms IU1638.Wfamily_to_list
#print axioms IU1638.Wlist_to_family
#print axioms IU1638.Wfamily_eq_list
#print axioms IU1638.family_iff_Budget
#print axioms IU1638.WU_eq_family
#print axioms IU1638.cohen
#print axioms IU1638.cohen_top
#print axioms IU1638.cohen_families
