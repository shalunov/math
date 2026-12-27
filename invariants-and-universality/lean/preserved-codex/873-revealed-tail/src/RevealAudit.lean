import RevealPlain
/-! Literal heads, definitions and transitive axiom inventory. -/
set_option pp.fullNames true
set_option pp.universes true
set_option pp.proofs false
set_option format.width 120
set_option pp.piBinderTypes true
set_option pp.funBinderTypes true

#check @IURevealed.revealed_tail
#check @IURevealed.borel_revealed_tail
#check @IURevealed.unmarked_revealed_tail
#check @IURevealed.least_cutoff
#check @IURevealed.decode_prefix
#check @IURevealed.recovered
#check @IURevealed.injective_index
#check @IURevealed.Tables.inverse_at
#check @IURevealed.Tables.words_at
#check @IURevealed.Tables.fibre
#check @IURevealed.Event.pull
#check @IURevealed.eventual_core
#check @IURevealed.index_borel
#check @IURevealed.legitimate_words
#check @IURevealed.zero_cutoff_read

#print IU821FO.Rel
#print IU821FO.Reads
#print IU821FO.Borel
#print IU821FO.Level
#print IU821FO.Cyl
#print IU823FO.Machine.Smallest
#print IURevealed.depth
#print IURevealed.priorWord
#print IURevealed.block
#print IURevealed.obs
#print IURevealed.mark
#print IURevealed.OnCore
#print IURevealed.query
#print IURevealed.Forecast
#print IURevealed.Predictor
#print IURevealed.Correct
#print IURevealed.Tail
#print IURevealed.Eventually
#print IURevealed.cutoff
#print IURevealed.encode
#print IURevealed.predict
#print IURevealed.appendBits
#print IURevealed.advance
#print IURevealed.decode
#print IURevealed.recover
#print IURevealed.pairSpace
#print IURevealed.markSpace
#print IURevealed.Attained
#print IURevealed.GraphOn
#print IURevealed.Test
#print IURevealed.Tests
#print IURevealed.cell
#print IURevealed.SigmaBits
#print IURevealed.RealBorel
#print IURevealed.Event
#print IURevealed.pre
#print IURevealed.BorelPredictor
#print IURevealed.Core
#print IURevealed.ExactOn
#print IURevealed.indexValue
#print IURevealed.inverseValue
#print IURevealed.depthKey
#print IURevealed.wordValue
#print IURevealed.Tables
#print IURevealed.Fibre
#print IURevealed.FibreInjection
#print IURevealed.BorelIndex
#print IURevealed.Recovery
#print IURevealed.RealInjection

set_option pp.fullNames false
set_option pp.universes false
#print axioms IURevealed.depth
#print axioms IURevealed.depthD
#print axioms IURevealed.depth_s
#print axioms IURevealed.depth_zero
#print axioms IURevealed.depth_ge
#print axioms IURevealed.priorWord
#print axioms IURevealed.block
#print axioms IURevealed.prefixD
#print axioms IURevealed.blockD
#print axioms IURevealed.block_read
#print axioms IURevealed.obs
#print axioms IURevealed.obsV
#print axioms IURevealed.obs_eq
#print axioms IURevealed.obs_rel
#print axioms IURevealed.mark
#print axioms IURevealed.OnCore
#print axioms IURevealed.query
#print axioms IURevealed.Forecast
#print axioms IURevealed.Predictor
#print axioms IURevealed.forecastD
#print axioms IURevealed.Correct
#print axioms IURevealed.Tail
#print axioms IURevealed.Eventually
#print axioms IURevealed.correctD
#print axioms IURevealed.tailD
#print axioms IURevealed.eventuallyD
#print axioms IURevealed.cutoff
#print axioms IURevealed.cutoffD
#print axioms IURevealed.least_cutoff
#print axioms IURevealed.no_mistakes
#print axioms IURevealed.encode
#print axioms IURevealed.encodeD
#print axioms IURevealed.predict
#print axioms IURevealed.predictD
#print axioms IURevealed.appendBits
#print axioms IURevealed.appendD
#print axioms IURevealed.appendStep
#print axioms IURevealed.append_block
#print axioms IURevealed.advance
#print axioms IURevealed.advanceStep
#print axioms IURevealed.decode
#print axioms IURevealed.decodeD
#print axioms IURevealed.decode_s
#print axioms IURevealed.decode_prefix
#print axioms IURevealed.recover
#print axioms IURevealed.recoverV
#print axioms IURevealed.recovered
#print axioms IURevealed.injective_index
#print axioms IURevealed.pairSpace
#print axioms IURevealed.inPair
#print axioms IURevealed.markSpace
#print axioms IURevealed.mark_in
#print axioms IURevealed.mark_inj
#print axioms IURevealed.Attained
#print axioms IURevealed.attainedD
#print axioms IURevealed.GraphOn
#print axioms IURevealed.graph_on
#print axioms IURevealed.GraphOn.atKey
#print axioms IURevealed.GraphOn.lookup
#print axioms IURevealed.Test
#print axioms IURevealed.Tests
#print axioms IURevealed.cell
#print axioms IURevealed.cell_spec
#print axioms IURevealed.cell_mem
#print axioms IURevealed.cell_sub
#print axioms IURevealed.cellV
#print axioms IURevealed.cell_seq
#print axioms IURevealed.SigmaBits
#print axioms IURevealed.RealBorel
#print axioms IURevealed.Event
#print axioms IURevealed.make_event
#print axioms IURevealed.Event.congr
#print axioms IURevealed.all_event
#print axioms IURevealed.Event.neg
#print axioms IURevealed.Event.and
#print axioms IURevealed.event_const
#print axioms IURevealed.union_event
#print axioms IURevealed.inter_event
#print axioms IURevealed.coord_event
#print axioms IURevealed.bit_event
#print axioms IURevealed.cyl_event
#print axioms IURevealed.open_event
#print axioms IURevealed.obs_event
#print axioms IURevealed.pre
#print axioms IURevealed.preV
#print axioms IURevealed.pre_cell
#print axioms IURevealed.pre_mem
#print axioms IURevealed.pull_closed
#print axioms IURevealed.Event.pull
#print axioms IURevealed.BorelPredictor
#print axioms IURevealed.Core
#print axioms IURevealed.local_event
#print axioms IURevealed.block_local
#print axioms IURevealed.tables_event
#print axioms IURevealed.correct_event
#print axioms IURevealed.tail_event
#print axioms IURevealed.eventual_event
#print axioms IURevealed.eventual_core
#print axioms IURevealed.ExactOn
#print axioms IURevealed.indexValue
#print axioms IURevealed.inverseValue
#print axioms IURevealed.depthKey
#print axioms IURevealed.wordValue
#print axioms IURevealed.Tables
#print axioms IURevealed.build_tables
#print axioms IURevealed.Tables.index_at
#print axioms IURevealed.Tables.inverse_at
#print axioms IURevealed.Tables.words_at
#print axioms IURevealed.Fibre
#print axioms IURevealed.FibreInjection
#print axioms IURevealed.fibreD
#print axioms IURevealed.Tables.fibre
#print axioms IURevealed.BorelIndex
#print axioms IURevealed.least_event
#print axioms IURevealed.code_event
#print axioms IURevealed.index_borel
#print axioms IURevealed.Recovery
#print axioms IURevealed.revealed_tail
#print axioms IURevealed.borel_revealed_tail
#print axioms IURevealed.legitimate_words
#print axioms IURevealed.zero_cutoff_read
#print axioms IURevealed.real_event
#print axioms IURevealed.RealInjection
#print axioms IURevealed.unmarked_revealed_tail
