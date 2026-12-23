module
public import WholeStarUpperExact
public import ForestBridgeCutExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.WholeStar
open MenuNormalization ForestMenus OpenReceiver.Bank
noncomputable section

/-- Theorem 17.4.4 (`uni:val:whole-stars`). All inequalities in the
family budget q are stated, giving the exact joint number. Arbitrary
hosts do not weaken the lower bound. The forest restricts allowable
blocks without changing the cutoff for full ambient stars. -/
theorem uni_val_whole_stars (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) :
    let k := ladder μ
    let h₂ : 2 ≤ μ := CompleteBody.sourceTwoLe hμ
    (∀ q : Cardinal.{u}, (WholeStarCover μ k q h₂ ↔ WholeMinimum μ k ≤ q) ∧
      (WholeStarExternal μ k q h₂ ↔ WholeMinimum μ k ≤ q) ∧
      (WholeForestCover μ k q ↔ WholeMinimum μ k ≤ q)) ∧
    (WholeStarCover μ k 1 h₂ ↔ 2 ^ μ < k) ∧
    (WholeForestCover μ k 1 ↔ 2 ^ μ < k) := by
  dsimp only
  let k := ladder μ
  let h₂ : 2 ≤ μ := CompleteBody.sourceTwoLe hμ
  have hm : μ < k := (Body.mu_lt_rank μ 0).trans (Body.rank_lt_ladder μ 0)
  have hk : ℵ₀ ≤ k := hμ.trans hm.le
  have shape : PaletteBounded (sizePalette μ h₂) μ := fun _ _ h => h
  have forest : PaletteBounded (bridgePalette : Palette.{u}) μ := fun _ _ h => h.trans h₂
  have ext (q : Cardinal.{u}) : WholeStarExternal μ k q h₂ ↔ WholeStarCover μ k q h₂ :=
    menu_arbitrary_iff_internal _ _ _ hk h₂ q
  have graph (q : Cardinal.{u}) : WholeStarCover μ k q h₂ ↔ WholeMinimum μ k ≤ q :=
    ⟨fun h => whole_graph_lower hμ hm ((ext q).mpr h), Body.whole_upper shape hμ⟩
  have tree (q : Cardinal.{u}) : WholeForestCover μ k q ↔ WholeMinimum μ k ≤ q := by
    refine ⟨whole_forest_lower hμ hm,?_⟩
    intro h
    exact (bridge_cover_at h₂).mp (Body.whole_upper forest hμ h)
  have one : WholeMinimum μ k ≤ 1 ↔ 2 ^ μ < k :=
    (whole_minimum_one hμ hk).trans
      ⟨fun h => (continuum_dichotomy hμ).resolve_right (not_lt_of_ge h),fun h => h.le⟩
  exact ⟨fun q => ⟨graph q,(ext q).trans (graph q),tree q⟩,(graph 1).trans one,(tree 1).trans one⟩

#print axioms uni_val_whole_stars
end
end IU.Root.BlockIncidence.WholeStar
