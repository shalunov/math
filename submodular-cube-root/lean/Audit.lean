import Results
open CubeRoot

#print theorem1
#print Target
#print cover
#print theorem2
#print Learn
#print PolyFit
#print Machine.Runs
#print theorem2Indexed
#print FitsSamples
#print RealTime
#print BitTime
#print PMAC
#print Labels
#print iidMean
#print iidProb
#print prob
#print samples
#print SampleOrder
#print theorem3
#print AtRate
#print Rank
#print HardLearning
#print HardCoverage
#print HardSketch
#print errorMass
#print PolynomialBound
#print Run.realProgram
#print Run.bitProgram
#print Run.executeR
#print Run.executeQ
#print Run.advance
#print Run.loop
#print Run.search
#print Run.realLimit
#print Run.bitLimit
#print Cube.Fit.Bounded.AllBlocks
#print Cube.Fit.Bounded.Rational.Widths
#print Cube.Fit.Bounded.BlockOK
#print Cube.Fit.Bounded.InnerOK
#check Cube.Target.greedy
#print axioms Cube.Target.greedy
#check Cube.hitting_bound
#print axioms Cube.hitting_bound
#check Cube.farkas
#print axioms Cube.farkas
#check Cube.all_sets
#print axioms Cube.all_sets
#check Cube.Fit.Norm.compute_lp
#print axioms Cube.Fit.Norm.compute_lp
#check Cube.Fit.Norm.oracle_spec
#print axioms Cube.Fit.Norm.oracle_spec
#check Cube.Fit.Project.recover
#print axioms Cube.Fit.Project.recover
#check Cube.Fit.Bounded.sample_fit
#print axioms Cube.Fit.Bounded.sample_fit
#check Cube.Fit.Bounded.Rational.sample_fit
#print axioms Cube.Fit.Bounded.Rational.sample_fit
#check Cube.Fit.Bounded.Rational.train_eq
#print axioms Cube.Fit.Bounded.Rational.train_eq
#check Cube.Stat.uniform_generalization
#print axioms Cube.Stat.uniform_generalization
#check Cube.Stat.sample_order
#print axioms Cube.Stat.sample_order
#check Cube.Fit.Bounded.all_blocks
#print axioms Cube.Fit.Bounded.all_blocks
#check Cube.Fit.Bounded.stage_spec
#print axioms Cube.Fit.Bounded.stage_spec
#check Cube.Fit.Words.arithmetic
#print axioms Cube.Fit.Words.arithmetic
#check Cube.Fit.Words.compare
#print axioms Cube.Fit.Words.compare
#check Cube.Fit.Bounded.Rational.train_words
#print axioms Cube.Fit.Bounded.Rational.train_words
#check Cube.Labels.exists_expansion
#print axioms Cube.Labels.exists_expansion
#check Cube.Labels.independent_labels
#print axioms Cube.Labels.independent_labels
#check Cube.Labels.matroid_lower
#print axioms Cube.Labels.matroid_lower
#check Cube.Labels.training_lower
#print axioms Cube.Labels.training_lower
#check CubeRoot.allSets
#print axioms CubeRoot.allSets
#check CubeRoot.real_fit
#print axioms CubeRoot.real_fit
#check CubeRoot.rat_fit
#print axioms CubeRoot.rat_fit
#check CubeRoot.generalization
#print axioms CubeRoot.generalization
#check CubeRoot.sampleOrder
#print axioms CubeRoot.sampleOrder
#check CubeRoot.pmac_real
#print axioms CubeRoot.pmac_real
#check CubeRoot.pmac_rat
#print axioms CubeRoot.pmac_rat
#check CubeRoot.Run.search_spec
#print axioms CubeRoot.Run.search_spec
#check CubeRoot.Run.loop_spec
#print axioms CubeRoot.Run.loop_spec
#check CubeRoot.Run.blockRun_spec
#print axioms CubeRoot.Run.blockRun_spec
#check CubeRoot.Run.executeR_spec
#print axioms CubeRoot.Run.executeR_spec
#check CubeRoot.Run.executeQ_spec
#print axioms CubeRoot.Run.executeQ_spec
#check CubeRoot.Run.execute_cast
#print axioms CubeRoot.Run.execute_cast
#check CubeRoot.Run.predR_value
#print axioms CubeRoot.Run.predR_value
#check CubeRoot.Run.predQ_value
#print axioms CubeRoot.Run.predQ_value
#check CubeRoot.Run.real_spec
#print axioms CubeRoot.Run.real_spec
#check CubeRoot.Run.bit_spec
#print axioms CubeRoot.Run.bit_spec
#check CubeRoot.Run.real_poly
#print axioms CubeRoot.Run.real_poly
#check CubeRoot.Run.bit_poly
#print axioms CubeRoot.Run.bit_poly
#check CubeRoot.Run.real_time
#print axioms CubeRoot.Run.real_time
#check CubeRoot.Run.bit_time
#print axioms CubeRoot.Run.bit_time
#check CubeRoot.Bits.read_input
#print axioms CubeRoot.Bits.read_input
#check CubeRoot.Bits.write_eq
#print axioms CubeRoot.Bits.write_eq
#check CubeRoot.Bits.input_length
#print axioms CubeRoot.Bits.input_length
#check CubeRoot.samples_bits_le
#print axioms CubeRoot.samples_bits_le
#check CubeRoot.input_bits_le
#print axioms CubeRoot.input_bits_le
#check CubeRoot.output_bits_le
#print axioms CubeRoot.output_bits_le
#check CubeRoot.Machine.readRatInput
#print axioms CubeRoot.Machine.readRatInput
#check CubeRoot.Machine.readRealInput
#print axioms CubeRoot.Machine.readRealInput
#check CubeRoot.finite_fitting
#print axioms CubeRoot.finite_fitting
#check CubeRoot.learning
#print axioms CubeRoot.learning
#check CubeRoot.sketch_finite
#print axioms CubeRoot.sketch_finite
#check CubeRoot.rankValue_rank
#print axioms CubeRoot.rankValue_rank
#check CubeRoot.coverage_rate
#print axioms CubeRoot.coverage_rate
#check CubeRoot.sketch_rate
#print axioms CubeRoot.sketch_rate
#check CubeRoot.measurable_failure
#print axioms CubeRoot.measurable_failure
#check CubeRoot.hardLearning
#print axioms CubeRoot.hardLearning
#check CubeRoot.learning_rate
#print axioms CubeRoot.learning_rate
#check CubeRoot.lowerBounds
#print axioms CubeRoot.lowerBounds
#check CubeRoot.indexed_results
#print axioms CubeRoot.indexed_results
#check Cube.Dom.layers
#print axioms Cube.Dom.layers
#check Cube.Dom.soft_test
#print axioms Cube.Dom.soft_test
#check Cube.dual_parameters
#print axioms Cube.dual_parameters
#check Cube.Fit.feasible_margin
#print axioms Cube.Fit.feasible_margin
#check Cube.Fit.separate_spec
#print axioms Cube.Fit.separate_spec
#check Cube.Fit.Descent.find_point
#print axioms Cube.Fit.Descent.find_point
