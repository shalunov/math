import IU1853MeasurableStrongTree
import IU1853FixedBinaryObstruction

open Set Function MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation

/-- Color a strong tree by the tooth set of its distinguished comb.
This is defined on all membership-bit sequences without a choice of
parameterization of a strong tree. -/
noncomputable def strongTreeColour {N : Type*} (I : PrintedIdeal N) (u : BinNode → N)
    (a : BinNode → Bool) : Option Bool :=
  colorOfImage I (u '' bitSubset (readStrongTeeth a))

theorem strongTreeColour_apply {N : Type*} (I : PrintedIdeal N) (u : BinNode → N)
    {φ : BinNode → BinNode} (hφ : StrongBinary φ) :
    strongTreeColour I u (strongTreeBits φ) = combColor I u (φ ∘ standardTooth) := by
  unfold strongTreeColour
  rw [bitSubset_readStrongTeeth hφ]
  rfl

/-- Lines 725–728, using the fixed embedding type of Avilés–Todorcevic,
Theorem 4. Failure of separation would give a Borel three-coloring
of binary tree codes for which every infinite strong binary subtree
contains strong subtrees of different colors. -/
theorem printed_1853_strong_tree_obstruction {N : Type*} [Countable N]
    (I : PrintedIdeal N) (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) (hn : ¬ IsCountablySeparated I) :
    ∃ u : BinNode → N, IsGapInjection I u ∧
      @Measurable (BinNode → Bool) (Option Bool) _ ⊤ (strongTreeColour I u) ∧
      ∀ φ, StrongBinary φ →
        ∃ τ, StrongBinary τ ∧ range τ ⊆ range φ ∧
          strongTreeColour I u (strongTreeBits τ) ≠ strongTreeColour I u (strongTreeBits φ) := by
  obtain ⟨u,hu,hm,hno⟩ := printed_1853_fixed_binary_obstruction I hF ha hb hn
  refine ⟨u,hu,hm.comp measurable_readStrongTeeth,?_⟩
  intro φ hφ
  by_contra h
  obtain ⟨θ,hi,hd,_,hall⟩ := complete_subtree_one_comb_type hφ
  apply hno
  refine ⟨θ,hi,hd,strongTreeColour I u (strongTreeBits φ),?_⟩
  intro t ht hsub
  obtain ⟨ψ,hψ,he⟩ := hall t ht hsub
  have hr : range (φ ∘ ψ) ⊆ range φ := by
    rintro _ ⟨s,rfl⟩
    exact mem_range_self _
  have heq : strongTreeColour I u (strongTreeBits (φ ∘ ψ)) =
      strongTreeColour I u (strongTreeBits φ) :=
    not_not.1 (fun hne => h ⟨φ ∘ ψ,hφ.comp hψ,hr,hne⟩)
  have ht' : (φ ∘ ψ) ∘ standardTooth = t := funext he
  rwa [strongTreeColour_apply I u (hφ.comp hψ),ht'] at heq

#print axioms strongTreeColour_apply
#print axioms printed_1853_strong_tree_obstruction

end InvariantsUniversality.Return.CountableSeparation
