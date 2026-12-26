import FaceApplications1794
import FaceDecoders1794
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false

#check @IU1631.exactTransfer
#check @InvariantsUniversality.MissingColors.missing_colors_exact_at_strong_limit
#check @IU1794.ground_faces
#print IU1794.Face
#print IU1794.faceSystem
#print IU1794.outputDecoder
#print IU1794.outputCovers
#print IU1794.Power.Exact
#print IU1794.FaceSizes
#print IU1794.ExactReal
#print IU1794.FaceResult
#print IU1794.AllFaces
#check @IU1794.general_extension
#check @IU1794.FaceResult.omitList
#check @IU1794.of_cohen_reals
#check @IU1794.jump_receiver
#check @IU1794.cohen_real_count
#check @IU1794.cohen_extension
#check @IU1794.gch_extension
#check @IU1794.face_applications
#check @IU1794.FaceResult.omitDecoders
#print axioms InvariantsUniversality.MissingColors.missing_colors_exact_at_strong_limit
#print axioms IU1631.exactTransfer
#print axioms IU1794.Tuple
#print axioms IU1794.Face
#print axioms IU1794.dropFace
#print axioms IU1794.TaggedFace
#print axioms IU1794.tag
#print axioms IU1794.shared_face
#print axioms IU1794.tag_injective
#print axioms IU1794.joint
#print axioms IU1794.faceSystem
#print axioms IU1794.key_eq
#print axioms IU1794.ReadsFaces
#print axioms IU1794.reads_iff
#print axioms IU1794.cover_iff
#print axioms IU1794.theta
#print axioms IU1794.stage_lt_theta
#print axioms IU1794.mu_le_theta
#print axioms IU1794.theta_strong
#print axioms IU1794.theta_lt
#print axioms IU1794.power_aleph0
#print axioms IU1794.theta_gch
#print axioms IU1794.extend
#print axioms IU1794.join
#print axioms IU1794.front
#print axioms IU1794.extendFace
#print axioms IU1794.old_drop
#print axioms IU1794.last_drop
#print axioms IU1794.extend_size
#print axioms IU1794.stepRank
#print axioms IU1794.step_unbounded
#print axioms IU1794.first_unbounded
#print axioms IU1794.next_axis_size
#print axioms IU1794.obstruction
#print axioms IU1794.value_of_exact
#print axioms IU1794.omitted_table
#print axioms IU1794.Ground
#print axioms IU1794.ground_faces
#print axioms IU1794.Power.bits
#print axioms IU1794.Power.mem_bits
#print axioms IU1794.Power.bits_sub
#print axioms IU1794.Power.normalize
#print axioms IU1794.Power.name
#print axioms IU1794.Power.mem_name
#print axioms IU1794.Power.onto
#print axioms IU1794.Power.Exact
#print axioms IU1794.Power.Exact.no_shorter
#print axioms IU1794.Power.Exact.no_small
#print axioms IU1794.Power.upper_of_count
#print axioms IU1794.Power.pull
#print axioms IU1794.Power.pull_read
#print axioms IU1794.Power.onto_restrict
#print axioms IU1794.Power.exact_of_codes
#print axioms IU1794.Power.old
#print axioms IU1794.Power.old_distinct
#print axioms IU1794.Power.exact
#print axioms IU1794.Power.Enumeration
#print axioms IU1794.Power.Exact.enumeration
#print axioms IU1794.Power.enumeration_of_codes
#print axioms IU1794.checkedCarrier
#print axioms IU1794.checkedCarrier_mem
#print axioms IU1794.checkedCarrier_small
#print axioms IU1794.checkedBound
#print axioms IU1794.checkedBound_of_le
#print axioms IU1794.noSurjection
#print axioms IU1794.FaceSizes
#print axioms IU1794.tuple_bound
#print axioms IU1794.faceSizes
#print axioms IU1794.outputDecoder
#print axioms IU1794.outputTable
#print axioms IU1794.outputList
#print axioms IU1794.outputCovers
#print axioms IU1794.outputTruth
#print axioms IU1794.ordinal_outputs
#print axioms IU1794.outputNumber
#print axioms IU1794.outputCorrect
#print axioms IU1794.outputFamilyCovers
#print axioms IU1794.outputFamilyTruth
#print axioms IU1794.ordinal_output_families
#print axioms IU1794.output_graph_table
#print axioms IU1794.output_decoder_congr
#print axioms IU1794.output_correct_congr
#print axioms IU1794.output_family_to_list
#print axioms IU1794.list_to_output_family
#print axioms IU1794.output_family_eq_list
#print axioms IU1794.Alphabet
#print axioms IU1794.Alphabet.ordinals
#print axioms IU1794.Alphabet.reals
#print axioms IU1794.Alphabet.map
#print axioms IU1794.Alphabet.map_at
#print axioms IU1794.Alphabet.map_typed
#print axioms IU1794.Alphabet.changeTable
#print axioms IU1794.Alphabet.changeTable_typed
#print axioms IU1794.Alphabet.changeDecoder
#print axioms IU1794.Alphabet.changeDecoder_read
#print axioms IU1794.Alphabet.changeDecoder_le
#print axioms IU1794.Alphabet.changeDecoder_at
#print axioms IU1794.Alphabet.changeDecoder_typed
#print axioms IU1794.Alphabet.changeDecoder_target
#print axioms IU1794.Alphabet.changeList
#print axioms IU1794.Alphabet.changeList_read
#print axioms IU1794.Alphabet.changeList_covers
#print axioms IU1794.Alphabet.recode_truth
#print axioms IU1794.real_truth
#print axioms IU1794.Cantor
#print axioms IU1794.outputAtLength
#print axioms IU1794.familyNumber
#print axioms IU1794.ExactReal
#print axioms IU1794.exact_real
#print axioms IU1794.FaceResult
#print axioms IU1794.AllFaces
#print axioms IU1794.extend_ground
#print axioms IU1794.from_transfer
#print axioms IU1794.general_extension
#print axioms IU1794.misses
#print axioms IU1794.misses_congr
#print axioms IU1794.ExactReal.omitList
#print axioms IU1794.FaceResult.omitList
#print axioms IU1794.count_reals
#print axioms IU1794.CohenAlgebra
#print axioms IU1794.count_finite
#print axioms IU1794.cohen_transfer
#print axioms IU1794.of_cohen_reals
#print axioms IU1794.gch_axes
#print axioms IU1794.jump_receiver
#print axioms IU1794.cohen_real_count
#print axioms IU1794.cohen_extension
#print axioms IU1794.cohen_bound_preserved
#print axioms IU1794.gch_extension
#print axioms IU1794.face_applications
#print axioms IU1794.FaceResult.omitDecoders

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mods := #[`FaceTest1794, `FaceBeth1794, `FaceInduction1794, `FaceGround1794, `FacePower1794, `FaceEnumDefs1794, `FaceEnumeration1794, `FaceSizes1794, `FaceOutputs1794, `FaceFamilies1794, `FaceRecode1794, `FaceExtension1794, `FaceMiss1794, `FaceCohen1794, `FaceColumns1794, `FaceApplications1794, `FaceDecoders1794]
  let mut count : Nat := 0
  let mut found : NameSet := {}
  for (decl,_) in env.constants do
    let some mid := env.getModuleIdxFor? decl | continue
    let mn := env.header.moduleNames[mid.toNat]!
    if mods.contains mn then
      found := found.insert mn
      count := count + 1
      let deps ← collectAxioms decl
      for dep in deps do
        unless allowed.contains dep do
          throwError "unexpected axiom {dep} on {decl}"
  for mn in mods do
    unless found.contains mn do throwError "missing module {mn}"
  logInfo m!"Standard axiom audit passed on {count} declarations across {mods.size} modules."
