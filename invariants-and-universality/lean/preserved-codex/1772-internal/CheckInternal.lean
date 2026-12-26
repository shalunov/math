import IU1772Internal

/-! §17.7.2, Prescribed local failures. Internal W-name version
with pointwise interpretation of the graph-specific witnesses. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
open SparseSpectrum MixedSupport MixedSupport.Gate Internal
variable {κ : Cardinal.{u}}
open scoped Classical
example
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hκ : κ.IsSingular) (ν : Index κ → Cardinal.{u})
    (reg : ∀ i, (ν i).IsRegular) (below : ∀ i, ν i < κ)
    (cof : ∀ b < κ, ∃ i, b < ν i)
    (first : ∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i)
    (space : Spacing ν) (S : Set (Index κ)) :
    ∃ A : GroundScale κ 0, A.ν = ν ∧ ∃ d, OnSites A S gch d ∧
      PrintedDisplays A S d ∧ Details A S d ∧ GateConclusions A S gch d ∧
      Simultaneous A S gch d ∧ OriginalSources A S gch d ∧ InternalDisplays A S d :=
  uni_val_mixed_internal gch hκ ν reg below cof first space S
end MixedBV
end

#check MixedBV.uni_val_mixed_internal
#print MixedBV.InternalDisplays
#print MixedBV.PrintedDisplays
#print MixedBV.OriginalSources
#print MixedBV.Cofinalities
#print MixedBV.ProductOrder
#print MixedBV.Internal.Answer
#print MixedBV.Internal.SpectrumAt
#print MixedBV.Internal.NamedMinimum
#print MixedBV.Internal.Relational
#print MixedBV.Internal.Served
#print MixedBV.Internal.Raw
#print MixedBV.Internal.Back
#print MixedBV.Internal.Model
#print MixedBV.Internal.Model.Copy
#print MixedBV.Internal.Model.Least
#print MixedBV.Internal.Model.Covers
#print MixedBV.Internal.Model.Inside
#print MixedBV.Internal.Generic
#print MixedBV.Internal.Point.Prime
#print MixedBV.Internal.Guest
#print MixedBV.Internal.Mode.accepts
#print MixedBV.Internal.Exact
#print MixedBV.Internal.Satisfies
#print MixedBV.Internal.ListOn
#print MixedBV.Internal.Graph
#print MixedBV.Internal.Family
#print MixedBV.Internal.FunctionOn
#print MixedBV.Internal.Injection
#print axioms IU1635.uni_locked_block_complete
#print axioms MixedBV.uni_val_mixed
#print axioms MixedBV.Internal.selectTwo
#print axioms MixedBV.Internal.ListOn.member
#print axioms MixedBV.Internal.Injection.list
#print axioms MixedBV.Internal.ListOn.read
#print axioms MixedBV.Internal.ListOn.inject
#print axioms MixedBV.Internal.size_iff
#print axioms MixedBV.Internal.ListOn.functionOn
#print axioms MixedBV.Internal.FunctionOn.normalize
#print axioms MixedBV.Internal.Graph.left
#print axioms MixedBV.Internal.Graph.right
#print axioms MixedBV.Internal.Graph.arbitrary
#print axioms MixedBV.Internal.family_of_relation
#print axioms MixedBV.Internal.Family.lookup
#print axioms MixedBV.Internal.Mode.agrees.read
#print axioms MixedBV.Internal.Mode.agrees.sub
#print axioms MixedBV.Internal.Mode.accepts.read
#print axioms MixedBV.Internal.Mode.normal
#print axioms MixedBV.Internal.Mode.host_change
#print axioms MixedBV.Internal.Mode.sends.map
#print axioms MixedBV.Internal.Mode.map_unrestricted
#print axioms MixedBV.Internal.Mode.from_names
#print axioms MixedBV.Internal.Mode.to_names
#print axioms MixedBV.Internal.reverse_cut
#print axioms MixedBV.Internal.Mode.Preserves.cut
#print axioms MixedBV.Internal.rows_exact
#print axioms MixedBV.Internal.relation_mem
#print axioms MixedBV.Internal.Embeds.fullSource
#print axioms MixedBV.Internal.Embeds.fullTarget
#print axioms MixedBV.Internal.extract
#print axioms MixedBV.Internal.internalize
#print axioms MixedBV.Internal.names_iff
#print axioms MixedBV.Internal.can_label
#print axioms MixedBV.Internal.family_iff
#print axioms MixedBV.Internal.ordinary_iff
#print axioms MixedBV.Internal.valency_iff
#print axioms MixedBV.Internal.bipartite_iff
#print axioms MixedBV.Internal.forest_iff
#print axioms MixedBV.Internal.unrestricted_below
#print axioms MixedBV.Internal.unrestricted_upper
#print axioms MixedBV.Internal.attain
#print axioms MixedBV.Internal.exact_of_number
#print axioms MixedBV.Internal.unrestricted_exact
#print axioms MixedBV.Internal.numbers
#print axioms MixedBV.Internal.Embeds.cut
#print axioms MixedBV.Internal.answers_le
#print axioms MixedBV.Internal.answers_mem
#print axioms MixedBV.Internal.area_ne
#print axioms MixedBV.Internal.Receives.area
#print axioms MixedBV.Internal.Patch.name_eq
#print axioms MixedBV.Internal.Patch.result_mem
#print axioms MixedBV.Internal.Patch.chooseResult
#print axioms MixedBV.Internal.Patch.maximal
#print axioms MixedBV.Internal.refine_cover
#print axioms MixedBV.Internal.Receives.realizes
#print axioms MixedBV.Internal.Realizes.local_cover
#print axioms MixedBV.Internal.result_of_exact
#print axioms MixedBV.Internal.flipEq
#print axioms MixedBV.Internal.same
#print axioms MixedBV.Internal.chain
#print axioms MixedBV.Internal.transport
#print axioms MixedBV.Internal.casesOnJoin
#print axioms MixedBV.Internal.walk_sub
#print axioms MixedBV.Internal.Graph.edge
#print axioms MixedBV.Internal.Graph.atMost
#print axioms MixedBV.Internal.Piece.cut
#print axioms MixedBV.Internal.pieces
#print axioms MixedBV.Internal.piece_match
#print axioms MixedBV.Internal.one_one
#print axioms MixedBV.Internal.Graph.link
#print axioms MixedBV.Internal.Graph.metric
#print axioms MixedBV.Internal.in_context
#print axioms MixedBV.Internal.piece_signs
#print axioms MixedBV.Internal.piece_back
#print axioms MixedBV.Internal.Patch.targets
#print axioms MixedBV.Internal.Evidence.support
#print axioms MixedBV.Internal.truth_total
#print axioms MixedBV.Internal.truth_inj
#print axioms MixedBV.Internal.truth_signs
#print axioms MixedBV.Internal.selectOne
#print axioms MixedBV.Internal.Back.sub
#print axioms MixedBV.Internal.Back.join
#print axioms MixedBV.Internal.truth_back
#print axioms MixedBV.Internal.selectImage
#print axioms MixedBV.Internal.Back.pick
#print axioms MixedBV.Internal.Generic.prime
#print axioms MixedBV.Internal.Model.link_eval
#print axioms MixedBV.Internal.Model.walk_eval
#print axioms MixedBV.Internal.Model.readsMap
#print axioms MixedBV.Internal.Model.reverse
#print axioms MixedBV.Internal.Model.evaluate
#print axioms MixedBV.Internal.prime_below
#print axioms MixedBV.Internal.prime_exists
#print axioms MixedBV.Internal.Model.interpret
#print axioms MixedBV.Internal.Model.covers_iff
#print axioms MixedBV.Internal.Model.least
#print axioms MixedBV.Internal.spectrumAt
#print axioms MixedBV.Internal.ListOn.pair_unique
#print axioms MixedBV.Internal.Model.compare
#print axioms MixedBV.Internal.Model.index_size
#print axioms MixedBV.Internal.Model.vertex_size
#print axioms MixedBV.Internal.Model.degrees
#print axioms MixedBV.Internal.raw_of_truth
#print axioms MixedBV.Internal.row_one
#print axioms MixedBV.Internal.Back.coordinates
#print axioms MixedBV.Internal.context_eq
#print axioms MixedBV.Internal.Raw.coordinates
#print axioms MixedBV.Internal.served_iff
#print axioms MixedBV.Internal.relational_iff
#print axioms MixedBV.Internal.Model.relational
#print axioms MixedBV.Internal.minimum
#print axioms MixedBV.Internal.answer
#print axioms MixedBV.internal_displays
#print axioms MixedBV.uni_val_mixed_internal
