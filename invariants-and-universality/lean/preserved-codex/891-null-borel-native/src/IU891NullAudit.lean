import IU891NullAvoidance

/-! Named signatures and transitive axiom reports for the scoped results. -/
set_option autoImplicit false
set_option pp.proofs false

#check @IU891.Timed.null_borel_to_native
#print axioms IU891.Timed.null_borel_to_native
#check @IU891.Timed.NullTransfer.rank_bound
#print axioms IU891.Timed.NullTransfer.rank_bound
#check @IU891.Timed.NullTransfer.ranks_into_words
#print axioms IU891.Timed.NullTransfer.ranks_into_words
#check @IU891.Timed.NullTransfer.tags_budget
#print axioms IU891.Timed.NullTransfer.tags_budget
#check @IU891.Timed.NullTransfer.Ranks
#print axioms IU891.Timed.NullTransfer.Ranks
#check @IU891.Timed.NullTransfer.ranksD
#print axioms IU891.Timed.NullTransfer.ranksD
#check @IU891.Timed.NullTransfer.rank_empty
#print axioms IU891.Timed.NullTransfer.rank_empty
#check @IU891.Timed.NullTransfer.rank_grow
#print axioms IU891.Timed.NullTransfer.rank_grow
#check @IU891.Timed.NullTransfer.exactD
#print axioms IU891.Timed.NullTransfer.exactD
#check @IU891.Timed.NullTransfer.exact_count
#print axioms IU891.Timed.NullTransfer.exact_count
#check @IU891.Timed.NullTransfer.number
#print axioms IU891.Timed.NullTransfer.number
#check @IU891.Timed.NullTransfer.number_zero
#print axioms IU891.Timed.NullTransfer.number_zero
#check @IU891.Timed.NullTransfer.number_one
#print axioms IU891.Timed.NullTransfer.number_one
#check @IU891.Timed.NullTransfer.number_pos
#print axioms IU891.Timed.NullTransfer.number_pos
#check @IU891.Timed.NullTransfer.number_succ
#print axioms IU891.Timed.NullTransfer.number_succ
#check @IU891.Timed.NullTransfer.price
#print axioms IU891.Timed.NullTransfer.price
#check @IU891.Timed.NullTransfer.weight
#print axioms IU891.Timed.NullTransfer.weight
#check @IU891.Timed.NullTransfer.weight_succ
#print axioms IU891.Timed.NullTransfer.weight_succ
#check @IU891.Timed.NullTransfer.weight_positive
#print axioms IU891.Timed.NullTransfer.weight_positive
#check @IU891.Timed.NullTransfer.price_lt
#print axioms IU891.Timed.NullTransfer.price_lt
#check @IU891.Timed.NullTransfer.positive_below
#print axioms IU891.Timed.NullTransfer.positive_below
#check @IU891.Timed.NullTransfer.ExactMass
#print axioms IU891.Timed.NullTransfer.ExactMass
#check @IU891.Timed.NullTransfer.exact_iff
#print axioms IU891.Timed.NullTransfer.exact_iff
#check @IU891.Timed.NullTransfer.certified
#print axioms IU891.Timed.NullTransfer.certified
#check @IU891.Timed.NullTransfer.identify
#print axioms IU891.Timed.NullTransfer.identify
#check @IU891.Timed.NullTransfer.entry
#print axioms IU891.Timed.NullTransfer.entry
#check @IU891.Timed.NullTransfer.null_open
#print axioms IU891.Timed.NullTransfer.null_open
#check @IU891.Timed.NullTransfer.sum_read
#print axioms IU891.Timed.NullTransfer.sum_read
#check @IU891.Timed.NullTransfer.exact_insert
#print axioms IU891.Timed.NullTransfer.exact_insert
#check @IU891.Timed.NullTransfer.exact_empty
#print axioms IU891.Timed.NullTransfer.exact_empty
#check @IU891.Timed.NullTransfer.exact_cell
#print axioms IU891.Timed.NullTransfer.exact_cell
#check @IU891.Timed.NullTransfer.cellV
#print axioms IU891.Timed.NullTransfer.cellV
#check @IU891.Timed.NullTransfer.good
#print axioms IU891.Timed.NullTransfer.good
#check @IU891.Timed.NullTransfer.goodD
#print axioms IU891.Timed.NullTransfer.goodD
#check @IU891.Timed.NullTransfer.tags
#print axioms IU891.Timed.NullTransfer.tags
#check @IU891.Timed.NullTransfer.tags_mem
#print axioms IU891.Timed.NullTransfer.tags_mem
#check @IU891.Timed.NullTransfer.open_hit
#print axioms IU891.Timed.NullTransfer.open_hit
#check @IU891.Timed.NullTransfer.seen_inside
#print axioms IU891.Timed.NullTransfer.seen_inside
#check @IU891.Timed.NullTransfer.level_inside
#print axioms IU891.Timed.NullTransfer.level_inside

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.null_borel_to_native

open IU823FO (Model)
open IU862.Native.Bridge (bits encode)
open IU.SmallTests (NullBorel)
attribute [local instance] IU891.Timed.structureOf

-- Exact second client type in timed-obstruction receipts/coimport-client.strict.
#check (show ∀ (M : Model) (_ : IU823FO.AD M) (μ : M.obj), IU822Internal.fairCoin μ →
  ∀ e : M.obj, NullBorel μ e (bits M) M.omega → IU881.Fair M (fun z => ¬ M.mem (encode z) e)
  from IU891.Timed.null_borel_to_native)
