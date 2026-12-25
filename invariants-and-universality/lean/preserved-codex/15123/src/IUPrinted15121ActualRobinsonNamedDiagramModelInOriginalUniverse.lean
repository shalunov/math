import IUPrinted15121ActualRobinsonFullNamedDiagramSatisfiableFromFiniteCuts
import IUPrinted15123ActualSameBoundOriginalLanguageLöwenheimSkolemCut
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! A model of the exact named diagram in the original carrier universe.
Finite original symbol type may live in a larger universe; it is not
silently reindexed or replaced. -/

open FirstOrder
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

theorem actual_satisfiable_model_in_carrier_universe
    {L : FirstOrder.Language.{v,0}} (T : L.Theory)
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ)
    (hL : Cardinal.lift.{u} L.card ≤ Cardinal.lift.{v} κ)
    (sat : T.IsSatisfiable) :
    Nonempty (FirstOrder.Language.Theory.ModelType.{v,0,u} T) := by
  classical
  let M := sat.some
  by_cases h : Cardinal.lift.{v} κ ≤ Cardinal.lift.{u} #M
  · obtain ⟨N,⟨e⟩,hN⟩ :=
      FirstOrder.Language.exists_elementaryEmbedding_card_eq_of_le L M κ hκ hL h
    let _ : Nonempty N := Cardinal.mk_ne_zero_iff.mp (hN.symm ▸ (Cardinal.aleph0_pos.trans_le hκ).ne')
    let _ : N ⊨ T := (e.theory_model_iff T).mpr inferInstance
    exact ⟨FirstOrder.Language.Theory.ModelType.of T N⟩
  · have hg : Cardinal.lift.{u} #M ≤ Cardinal.lift.{v} #(κ.out) := by
      rw [Cardinal.mk_out]
      exact (lt_of_not_ge h).le
    let e := Classical.choice (Cardinal.lift_mk_le'.mp hg)
    let _ : Small.{u} M := small_of_injective e.injective
    exact ⟨M.shrink⟩

variable {σ : Signature.{v}} {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]

theorem actual_robinson_named_diagram_model_in_original_universe
    [Finite σ.Op] [Nonempty X]
    (f : Hom σ X Y) (hf : Function.Injective f.toFun)
    (reflect : ∀ n m (φ : ActualPrimitiveMatrix σ n m) (a : Fin n→X),
      φ.originalPrimitiveFormula.Realize (f.toFun ∘ a) → φ.originalPrimitiveFormula.Realize a) :
    Nonempty (FirstOrder.Language.Theory.ModelType.{max v u,0,u} (actualRobinsonDiagram f)) := by
  let L := σ.actualFirstOrderLanguage
  let κ : Cardinal.{u} := max Cardinal.aleph0 #Y
  have hκ : Cardinal.aleph0 ≤ κ := le_max_left _ _
  have hLy : Cardinal.lift.{u} (L[[Y]]).card ≤ Cardinal.lift.{max v u} κ := by
    rw [FirstOrder.Language.card_withConstants,Cardinal.lift_add]
    apply Cardinal.add_le_of_le (Cardinal.aleph0_le_lift.mpr hκ)
    · exact (Cardinal.lift_le_aleph0.mpr (Cardinal.lift_le_aleph0.mpr
        (MixedProfiles.actualOperationLanguage_card_lt_aleph0 σ).le)).trans
        (Cardinal.aleph0_le_lift.mpr hκ)
    · simpa only [Cardinal.lift_lift] using
        (Cardinal.lift_le.mpr (le_max_right Cardinal.aleph0 #Y) :
          Cardinal.lift.{max v u} #Y ≤ Cardinal.lift.{max v u} κ)
  exact actual_satisfiable_model_in_carrier_universe (actualRobinsonDiagram f) κ hκ hLy
    (actual_robinson_diagram_satisfiable f hf reflect)

end
end InvariantsUniversality.ResidualDetector
