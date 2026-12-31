import CohenAssembly.Theorem
open CohenAssembly
#check CohenAssembly.windowR
#check CohenAssembly.windowL
#check CohenAssembly.window_large
#check CohenAssembly.window_eq
#check CohenAssembly.full_price
#check CohenAssembly.window_debit
#check CohenAssembly.localize
#check CohenAssembly.eventually_on
#check CohenAssembly.everyR
#check CohenAssembly.finiteD
#check CohenAssembly.finiteR
#check CohenAssembly.finiteL
#check CohenAssembly.finite_grow
#check CohenAssembly.high_grow
#check CohenAssembly.every_approx
#check CohenAssembly.high_of_full
#check CohenAssembly.dropD
#check CohenAssembly.high_not_small
#check CohenAssembly.oracle_ext
#check CohenAssembly.step_change
#check CohenAssembly.chart_change
#check CohenAssembly.chart_grow
#check CohenAssembly.chartPC
#check CohenAssembly.chart_stages
#check CohenAssembly.chart_iff
#check CohenAssembly.boxL
#check CohenAssembly.largeAt_iff
#check CohenAssembly.largeAt_change
#check CohenAssembly.largeAt_grow
#check CohenAssembly.boxPC
#check CohenAssembly.largeAtPC
#check CohenAssembly.largeAtD
#check CohenAssembly.returnsD
#check CohenAssembly.finerD
#check CohenAssembly.finerPC
#check CohenAssembly.finer.down
#check CohenAssembly.finer.cyl
#check CohenAssembly.misses_open
#check CohenAssembly.missesD
#check CohenAssembly.regular_code
#check CohenAssembly.rowD
#check CohenAssembly.row_open
#check CohenAssembly.holeD
#check CohenAssembly.hole_open
#check CohenAssembly.thick_iff
#check CohenAssembly.soughtPC
#check CohenAssembly.seek_iff
#check CohenAssembly.projection_stages
#check CohenAssembly.projection_iff
#check CohenAssembly.candidates_effective
#check CohenAssembly.residual.map
#check CohenAssembly.residual.and
#check CohenAssembly.residual_all
#check CohenAssembly.regular_all
#check CohenAssembly.regular_rows
#check CohenAssembly.regular_holes
#check CohenAssembly.passD
#check CohenAssembly.chosenD
#check CohenAssembly.thickD
#check CohenAssembly.liveD
#check CohenAssembly.live_open
#check CohenAssembly.residual_typical
#check CohenAssembly.typical.promote
#check CohenAssembly.typical.accept
#check CohenAssembly.typical.cover
#check CohenAssembly.failsD
#check CohenAssembly.failsR
#check CohenAssembly.spreads_iff
#check CohenAssembly.spreadsD
#check CohenAssembly.spreads_mono
#check CohenAssembly.fails.spread
#check CohenAssembly.run_unique
#check CohenAssembly.safeD
#check CohenAssembly.safe_mono
#check CohenAssembly.fails.avoid
#check CohenAssembly.common_index
#check CohenAssembly.candidate_exists
#check CohenAssembly.limsup_contradiction
#check CohenAssembly.thin_failures
#check CohenAssembly.diffuseD
#check CohenAssembly.diffuse_residual
#check CohenAssembly.programBadD
#check CohenAssembly.exceptionalR
#check CohenAssembly.all_failures_thin
#check CohenAssembly.exceptional_small
#check CohenAssembly.hidden_base
#print axioms CohenAssembly.windowR
#print axioms CohenAssembly.windowL
#print axioms CohenAssembly.window_large
#print axioms CohenAssembly.window_eq
#print axioms CohenAssembly.full_price
#print axioms CohenAssembly.window_debit
#print axioms CohenAssembly.localize
#print axioms CohenAssembly.eventually_on
#print axioms CohenAssembly.everyR
#print axioms CohenAssembly.finiteD
#print axioms CohenAssembly.finiteR
#print axioms CohenAssembly.finiteL
#print axioms CohenAssembly.finite_grow
#print axioms CohenAssembly.high_grow
#print axioms CohenAssembly.every_approx
#print axioms CohenAssembly.high_of_full
#print axioms CohenAssembly.dropD
#print axioms CohenAssembly.high_not_small
#print axioms CohenAssembly.oracle_ext
#print axioms CohenAssembly.step_change
#print axioms CohenAssembly.chart_change
#print axioms CohenAssembly.chart_grow
#print axioms CohenAssembly.chartPC
#print axioms CohenAssembly.chart_stages
#print axioms CohenAssembly.chart_iff
#print axioms CohenAssembly.boxL
#print axioms CohenAssembly.largeAt_iff
#print axioms CohenAssembly.largeAt_change
#print axioms CohenAssembly.largeAt_grow
#print axioms CohenAssembly.boxPC
#print axioms CohenAssembly.largeAtPC
#print axioms CohenAssembly.largeAtD
#print axioms CohenAssembly.returnsD
#print axioms CohenAssembly.finerD
#print axioms CohenAssembly.finerPC
#print axioms CohenAssembly.finer.down
#print axioms CohenAssembly.finer.cyl
#print axioms CohenAssembly.misses_open
#print axioms CohenAssembly.missesD
#print axioms CohenAssembly.regular_code
#print axioms CohenAssembly.rowD
#print axioms CohenAssembly.row_open
#print axioms CohenAssembly.holeD
#print axioms CohenAssembly.hole_open
#print axioms CohenAssembly.thick_iff
#print axioms CohenAssembly.soughtPC
#print axioms CohenAssembly.seek_iff
#print axioms CohenAssembly.projection_stages
#print axioms CohenAssembly.projection_iff
#print axioms CohenAssembly.candidates_effective
#print axioms CohenAssembly.residual.map
#print axioms CohenAssembly.residual.and
#print axioms CohenAssembly.residual_all
#print axioms CohenAssembly.regular_all
#print axioms CohenAssembly.regular_rows
#print axioms CohenAssembly.regular_holes
#print axioms CohenAssembly.passD
#print axioms CohenAssembly.chosenD
#print axioms CohenAssembly.thickD
#print axioms CohenAssembly.liveD
#print axioms CohenAssembly.live_open
#print axioms CohenAssembly.residual_typical
#print axioms CohenAssembly.typical.promote
#print axioms CohenAssembly.typical.accept
#print axioms CohenAssembly.typical.cover
#print axioms CohenAssembly.failsD
#print axioms CohenAssembly.failsR
#print axioms CohenAssembly.spreads_iff
#print axioms CohenAssembly.spreadsD
#print axioms CohenAssembly.spreads_mono
#print axioms CohenAssembly.fails.spread
#print axioms CohenAssembly.run_unique
#print axioms CohenAssembly.safeD
#print axioms CohenAssembly.safe_mono
#print axioms CohenAssembly.fails.avoid
#print axioms CohenAssembly.common_index
#print axioms CohenAssembly.candidate_exists
#print axioms CohenAssembly.limsup_contradiction
#print axioms CohenAssembly.thin_failures
#print axioms CohenAssembly.diffuseD
#print axioms CohenAssembly.diffuse_residual
#print axioms CohenAssembly.programBadD
#print axioms CohenAssembly.exceptionalR
#print axioms CohenAssembly.all_failures_thin
#print axioms CohenAssembly.exceptional_small
#print axioms CohenAssembly.hidden_base
