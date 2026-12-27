import IU891MixtureDominance

/-! Named signatures and transitive axiom reports for the scoped results. -/
set_option autoImplicit false
set_option pp.proofs false

#check @IU891.Timed.Mixture.Named
#print axioms IU891.Timed.Mixture.Named
#check @IU891.Timed.Mixture.namedD
#print axioms IU891.Timed.Mixture.namedD
#check @IU891.Timed.Mixture.Named.unique
#print axioms IU891.Timed.Mixture.Named.unique
#check @IU891.Timed.Mixture.choose_rows
#print axioms IU891.Timed.Mixture.choose_rows
#check @IU891.Timed.Mixture.WordCover
#print axioms IU891.Timed.Mixture.WordCover
#check @IU891.Timed.Mixture.wordCoverD
#print axioms IU891.Timed.Mixture.wordCoverD
#check @IU891.Timed.Mixture.word_cover
#print axioms IU891.Timed.Mixture.word_cover
#check @IU891.Timed.Mixture.qualified_rows
#print axioms IU891.Timed.Mixture.qualified_rows
#check @IU891.Timed.Mixture.SamplingLaw.dominates
#print axioms IU891.Timed.Mixture.SamplingLaw.dominates
#check @IU891.Timed.Mixture.oracle_mixture_law
#print axioms IU891.Timed.Mixture.oracle_mixture_law
#check @IU891.Timed.Mixture.oracle_mixture
#print axioms IU891.Timed.Mixture.oracle_mixture
#check @IU891.Timed.Mixture.SamplingLaw
#print axioms IU891.Timed.Mixture.SamplingLaw
#check @IU891.Timed.Mixture.sampling_law
#print axioms IU891.Timed.Mixture.sampling_law
#check @IU891.Timed.Mixture.SamplingLaw.avoids
#print axioms IU891.Timed.Mixture.SamplingLaw.avoids
#check @IU891.Timed.Mixture.mask
#print axioms IU891.Timed.Mixture.mask
#check @IU891.Timed.Mixture.mask_subset
#print axioms IU891.Timed.Mixture.mask_subset
#check @IU891.Timed.Mixture.mask_read
#print axioms IU891.Timed.Mixture.mask_read
#check @IU891.Timed.Mixture.mask_mass
#print axioms IU891.Timed.Mixture.mask_mass
#check @IU891.Timed.Mixture.good_mask
#print axioms IU891.Timed.Mixture.good_mask
#check @IU891.Timed.Mixture.program
#print axioms IU891.Timed.Mixture.program
#check @IU891.Timed.Mixture.programV
#print axioms IU891.Timed.Mixture.programV
#check @IU891.Timed.Mixture.program_default
#print axioms IU891.Timed.Mixture.program_default
#check @IU891.Timed.Mixture.program_eq
#print axioms IU891.Timed.Mixture.program_eq
#check @IU891.Timed.Mixture.run
#print axioms IU891.Timed.Mixture.run
#check @IU891.Timed.Mixture.sample
#print axioms IU891.Timed.Mixture.sample
#check @IU891.Timed.Mixture.runV
#print axioms IU891.Timed.Mixture.runV
#check @IU891.Timed.Mixture.sampleV
#print axioms IU891.Timed.Mixture.sampleV
#check @IU891.Timed.Mixture.onBits
#print axioms IU891.Timed.Mixture.onBits
#check @IU891.Timed.Mixture.onBits_spec
#print axioms IU891.Timed.Mixture.onBits_spec
#check @IU891.Timed.Mixture.sample_graph
#print axioms IU891.Timed.Mixture.sample_graph
#check @IU891.Timed.Mixture.projections
#print axioms IU891.Timed.Mixture.projections

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.Mixture.mask_mass

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.Mixture.sampling_law

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.Mixture.oracle_mixture_law

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.Mixture.oracle_mixture
