import IU1635Complete
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
universe u
#check (IU1635.uni_locked_block_complete : IU1635.Statement.{u})
#check (IU1635.clean_pair_lemma : IU1635.CleanPairLemma.{u})
#print IU1635.Hyp
#print IU1635.Q
#print IU1635.Preparation
#print IU1635.Negative
#print IU1635.Positive
#print IU1635.LockedBlock
#print IU1635.Gates.Script.Prepared
#print IU1635.Gates.Script.Clean
#print IU1635.Gates.Script.Amalgamation
#print IU1635.Original.PairStep
#print IU1635.CleanPairLemma
#print IU1635.clean_pair_lemma
#print IU1635.uni_locked_block_complete
#check IU1635.Gates.Script.Saturate
#print axioms IU1635.Gates.Script.Saturate
#check IU1635.Gates.Script.pending_round
#print axioms IU1635.Gates.Script.pending_round
#check IU1635.Gates.Script.saturate_segment
#print axioms IU1635.Gates.Script.saturate_segment
#check IU1635.Gates.Script.Saturate.complete
#print axioms IU1635.Gates.Script.Saturate.complete
#check IU1635.Gates.Script.earlier
#print axioms IU1635.Gates.Script.earlier
#check IU1635.Gates.Script.Inside
#print axioms IU1635.Gates.Script.Inside
#check IU1635.Gates.Script.Below
#print axioms IU1635.Gates.Script.Below
#check IU1635.Gates.Script.earlier_extends
#print axioms IU1635.Gates.Script.earlier_extends
#check IU1635.Gates.Script.earlier_below
#print axioms IU1635.Gates.Script.earlier_below
#check IU1635.Gates.Script.allowed_owner
#print axioms IU1635.Gates.Script.allowed_owner
#check IU1635.Gates.Script.slot
#print axioms IU1635.Gates.Script.slot
#check IU1635.Gates.Script.keep_earlier
#print axioms IU1635.Gates.Script.keep_earlier
#check IU1635.Gates.Script.legal_earlier
#print axioms IU1635.Gates.Script.legal_earlier
#check IU1635.Gates.Script.Plan
#print axioms IU1635.Gates.Script.Plan
#check IU1635.Gates.Script.plan
#print axioms IU1635.Gates.Script.plan
#check IU1635.Gates.Script.Plan.stages
#print axioms IU1635.Gates.Script.Plan.stages
#check IU1635.Gates.Script.Plan.task
#print axioms IU1635.Gates.Script.Plan.task
#check IU1635.Gates.Script.Plan.task_small
#print axioms IU1635.Gates.Script.Plan.task_small
#check IU1635.Gates.Script.Plan.task_at
#print axioms IU1635.Gates.Script.Plan.task_at
#check IU1635.Gates.Script.Plan.task_image
#print axioms IU1635.Gates.Script.Plan.task_image
#check IU1635.Gates.Script.Plan.task_safe
#print axioms IU1635.Gates.Script.Plan.task_safe
#check IU1635.Gates.Script.Plan.Done
#print axioms IU1635.Gates.Script.Plan.Done
#check IU1635.Gates.Script.Plan.Past
#print axioms IU1635.Gates.Script.Plan.Past
#check IU1635.Gates.Script.Plan.Past.mono
#print axioms IU1635.Gates.Script.Plan.Past.mono
#check IU1635.Gates.Script.Plan.Past.extends
#print axioms IU1635.Gates.Script.Plan.Past.extends
#check IU1635.Gates.Script.Plan.on_side
#print axioms IU1635.Gates.Script.Plan.on_side
#check IU1635.Gates.Script.Plan.new_allowed
#print axioms IU1635.Gates.Script.Plan.new_allowed
#check IU1635.Gates.Script.Plan.Place
#print axioms IU1635.Gates.Script.Plan.Place
#check IU1635.Gates.Script.Plan.Place.old_move
#print axioms IU1635.Gates.Script.Plan.Place.old_move
#check IU1635.Gates.Script.Plan.Place.distinct
#print axioms IU1635.Gates.Script.Plan.Place.distinct
#check IU1635.Gates.Script.Plan.Place.side_sign
#print axioms IU1635.Gates.Script.Plan.Place.side_sign
#check IU1635.Gates.Script.Plan.Place.agrees
#print axioms IU1635.Gates.Script.Plan.Place.agrees
#check IU1635.Gates.Script.Plan.Place.overlap
#print axioms IU1635.Gates.Script.Plan.Place.overlap
#check IU1635.Gates.Script.Plan.Place.shade
#print axioms IU1635.Gates.Script.Plan.Place.shade
#check IU1635.Gates.Script.Plan.Place.fixed
#print axioms IU1635.Gates.Script.Plan.Place.fixed
#check IU1635.Gates.Script.Plan.Place.prescribed
#print axioms IU1635.Gates.Script.Plan.Place.prescribed
#check IU1635.Gates.Script.Plan.Place.nextData
#print axioms IU1635.Gates.Script.Plan.Place.nextData
#check IU1635.Gates.Script.Plan.Place.fresh
#print axioms IU1635.Gates.Script.Plan.Place.fresh
#check IU1635.Gates.Script.Plan.Place.stronger
#print axioms IU1635.Gates.Script.Plan.Place.stronger
#check IU1635.Gates.Script.Plan.Place.done
#print axioms IU1635.Gates.Script.Plan.Place.done
#check IU1635.Gates.Script.Plan.Place.bounded
#print axioms IU1635.Gates.Script.Plan.Place.bounded
#check IU1635.Gates.Script.Plan.Place.no_ban
#print axioms IU1635.Gates.Script.Plan.Place.no_ban
#check IU1635.Gates.Script.Plan.Place.mixed
#print axioms IU1635.Gates.Script.Plan.Place.mixed
#check IU1635.Gates.Script.Plan.Place.next_legal
#print axioms IU1635.Gates.Script.Plan.Place.next_legal
#check IU1635.Gates.Script.Plan.Through
#print axioms IU1635.Gates.Script.Plan.Through
#check IU1635.Gates.Script.Plan.advance
#print axioms IU1635.Gates.Script.Plan.advance
#check IU1635.Gates.Script.Plan.Done.mono
#print axioms IU1635.Gates.Script.Plan.Done.mono
#check IU1635.Gates.Script.Plan.collect
#print axioms IU1635.Gates.Script.Plan.collect
#check IU1635.Gates.Script.Plan.assemble
#print axioms IU1635.Gates.Script.Plan.assemble
#check IU1635.Gates.Script.AmalgamateAt
#print axioms IU1635.Gates.Script.AmalgamateAt
#check IU1635.Gates.Script.Saturate.amalgamate
#print axioms IU1635.Gates.Script.Saturate.amalgamate
#check IU1635.Gates.Script.upFull
#print axioms IU1635.Gates.Script.upFull
#check IU1635.Gates.Script.prepared_before
#print axioms IU1635.Gates.Script.prepared_before
#check IU1635.Gates.Script.compare_prefix
#print axioms IU1635.Gates.Script.compare_prefix
#check IU1635.Gates.Script.all_segments
#print axioms IU1635.Gates.Script.all_segments
#check IU1635.Gates.Script.clean_pair
#print axioms IU1635.Gates.Script.clean_pair
#check IU1635.clean_pair_lemma
#print axioms IU1635.clean_pair_lemma
#check IU1635.uni_locked_block_complete
#print axioms IU1635.uni_locked_block_complete
