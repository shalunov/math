module
public import BoundedPaletteCofinalityExact
public import BoundedComponentPoolAboveExact
public import MainSingularValencyExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar
open MenuNormalization MenuTheorem OpenReceiver.Bank ForestHost
noncomputable section

theorem bounded_palette_one (α : Ordinal.{u}) {m : Cardinal.{u}} {P : Palette.{u}}
    (hLam : (ℵ_ α).IsSingular) (hP : PaletteBounded P m) (hM : ℵ₀ ≤ m)
    (hIndex : α.card ≤ m) (hBig : (2 : Cardinal.{u}) ^ m < ℵ_ α) :
    MenuInternalCover P m (ℵ_ α) 1 := by
  let c : Cardinal.{u} := 2 ^ m
  have hmc : m < c := Cardinal.cantor m
  have hχ : scaleCount α ≤ m := by
    change α.card + ℵ₀ ≤ m
    rw [Cardinal.add_eq_max' (le_refl ℵ₀)]
    exact max_le hIndex hM
  have hmx : max m (scaleCount α) < c := (max_le le_rfl hχ).trans_lt hmc
  apply (uni_val_menus_one α hLam (CompleteBody.sourceTwoLe hM) (hmx.trans hBig)).mpr
  refine ⟨c,hmx,hBig,?_⟩
  intro d
  exact (Body.bounded_palette_cofinality α hP hM hIndex hBig
    ((Order.succ_le_of_lt hmc).trans d.property) d.val.value_lt).trans d.property

theorem bounded_components_strong_limit (α : Ordinal.{u}) (hLam : (ℵ_ α).IsSingular)
    (hSL : (ℵ_ α).IsStrongLimit) (hIndex : scaleCount α < ℵ_ α) :
    ∃ H : CappedGraph (ℵ_ α), ∀ G : CappedGraph (ℵ_ α), ComponentBounded G →
      ∃ f : G.val.graph ↪g H.val.graph, PreservesEDist G.val.graph H.val.graph f ∧
        PreservesValency G.val.graph H.val.graph f := by
  have hω : ℵ₀ ≤ scaleCount α := le_add_self
  apply pool_componentwise_above (hω.trans_lt hIndex) hω hIndex
  intro m hm hI hκ
  apply (one_host_iff (CompleteBody.sourceTwoLe hm)).mp
  exact bounded_palette_one α hLam (fun _ _ h => h) hm (le_self_add.trans hI)
    (hSL.isStrongPrelimit hκ)

/-- Corollary 17.4.3 (`uni:val:block`): the exact forest joint number at
`ℵ_ω`, and the componentwise bounded-block upper at every nonfixed
singular strong limit. The second clause constructs a single actual
capped isometric and valency-preserving host. -/
theorem uni_val_block :
    (∀ q : Cardinal.{u}, ForestCover MainSingularValency.lambdaOmega q ↔ MainSingularValency.E ≤ q) ∧
    (∀ α : Ordinal.{u}, (ℵ_ α).IsSingular → (ℵ_ α).IsStrongLimit → scaleCount α < ℵ_ α →
      ∃ H : CappedGraph (ℵ_ α), ∀ G : CappedGraph (ℵ_ α), ComponentBounded G →
        ∃ f : G.val.graph ↪g H.val.graph, PreservesEDist G.val.graph H.val.graph f ∧
          PreservesValency G.val.graph H.val.graph f) :=
  ⟨MainSingularValency.forest_E_exact,bounded_components_strong_limit⟩

#print axioms uni_val_block
end
end IU.Root.BlockIncidence.WholeStar
