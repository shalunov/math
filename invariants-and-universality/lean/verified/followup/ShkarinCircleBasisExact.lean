module
public import ShkarinDenseCoreExact
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section
open scoped Classical Cardinal Topology
open Cardinal
namespace IU.Root.Ch17.JointGroups
noncomputable section

instance shkarin_zmodTwo_topology : TopologicalSpace (ZMod 2) := ⊥
instance shkarin_zmodTwo_discrete : DiscreteTopology (ZMod 2) := ⟨rfl⟩
instance shkarinUnitPositive : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
abbrev ShkarinAmbient := UnitAddCircle × ZMod 2

instance : CompactSpace ShkarinAmbient := inferInstanceAs (CompactSpace (_ × _))
instance : TopologicalSpace.MetrizableSpace ShkarinAmbient := inferInstanceAs (TopologicalSpace.MetrizableSpace (_ × _))

theorem shkarinAmbient_secondCountable : SecondCountableTopology ShkarinAmbient := by
  change SecondCountableTopology (UnitAddCircle × ZMod 2)
  infer_instance

theorem shkarin_rat_translate_circle_dense (x : ℝ) :
    DenseRange (fun q : ℚ => ((x+(q : ℝ) : ℝ) : UnitAddCircle)) := by
  have hr : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have h₁ : DenseRange (fun y : ℝ => x+y) := (Homeomorph.addLeft x).surjective.denseRange
  have hd : DenseRange (fun q : ℚ => x+(q : ℝ)) := h₁.comp hr (continuous_const.add continuous_id)
  have h₂ : DenseRange (fun y : ℝ => (y : UnitAddCircle)) :=
    (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ))).denseRange
  exact h₂.comp hd (AddCircle.continuous_mk' 1)

theorem shkarin_choose_rational_in_open (x : ℝ) {U : Set ShkarinAmbient}
    (hU : IsOpen U) (hU' : U.Nonempty) :
    ∃ q : ℚ, ∃ t : ZMod 2, (((x+(q : ℝ) : ℝ) : UnitAddCircle),t) ∈ U := by
  obtain ⟨⟨y,t⟩,hy⟩ := hU'
  let T := (fun z : UnitAddCircle => (z,t)) ⁻¹' U
  have hT : IsOpen T := hU.preimage (continuous_id.prodMk continuous_const)
  have hT' : T.Nonempty := ⟨y,hy⟩
  have hD : Dense (Set.range (fun q : ℚ => ((x+(q : ℝ) : ℝ) : UnitAddCircle))) :=
    shkarin_rat_translate_circle_dense x
  obtain ⟨z,hz,⟨a,rfl⟩⟩ := hD.inter_open_nonempty T hT hT'
  exact ⟨a,t,hz⟩

theorem shkarin_real_rank : Module.rank ℚ ℝ = 𝔠 := by
  refine (Module.Free.rank_eq_mk_of_infinite_lt ℚ ℝ ?_).trans Cardinal.mk_real
  simpa [Cardinal.mk_real] using Cardinal.aleph0_lt_continuum

def shkarinBasis : Module.Basis (Module.Free.ChooseBasisIndex ℚ ℝ) ℚ ℝ :=
  Module.Free.chooseBasis ℚ ℝ

abbrev ShkarinBasisIndex := Module.Free.ChooseBasisIndex ℚ ℝ
abbrev ShkarinGood := {i : ShkarinBasisIndex // shkarinBasis.repr (1 : ℝ) i = 0}

theorem shkarinBasisIndex_card : Cardinal.mk ShkarinBasisIndex = 𝔠 :=
  (Module.Free.rank_eq_card_chooseBasisIndex ℚ ℝ).symm.trans shkarin_real_rank

theorem shkarinGood_card : Cardinal.mk ShkarinGood = 𝔠 := by
  let I := ShkarinBasisIndex
  have hI : Infinite I := Cardinal.infinite_iff.mpr (shkarinBasisIndex_card.symm ▸ Cardinal.aleph0_le_continuum)
  let F := (shkarinBasis.repr (1 : ℝ)).support
  let S : Set I := {i | shkarinBasis.repr (1 : ℝ) i = 0}
  change Cardinal.mk S = 𝔠
  have hC : S = (F : Set I)ᶜ := by
    ext i
    simp [S,F]
  rw [hC,Cardinal.mk_compl_finset_of_infinite,shkarinBasisIndex_card]

#print axioms shkarinGood_card
end
end IU.Root.Ch17.JointGroups
