module
public import OrdinalFanDistinctExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar
open OrdinaryBlocks MenuNormalization ForestMenus ForestHost OrdinalFans
noncomputable section

abbrev WholeStarCover (μ κ q : Cardinal.{u}) (h₂ : 2 ≤ μ) :=
  MenuInternalCover (sizePalette μ h₂) μ κ q

abbrev WholeStarExternal (μ κ q : Cardinal.{u}) (h₂ : 2 ≤ μ) :=
  MenuArbitraryCover (sizePalette μ h₂) μ κ q

def WholeForestCover (μ κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (A B : ForestCode κ) => MenuEmb A.val.val.graph B.val.val.graph μ) q

instance smallSubsetInclusion (X : Type u) (κ : Cardinal.{u}) : Preorder (SmallSubset X κ) where
  le x y := x.val ⊆ y.val
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans

def WholeMinimum (μ κ : Cardinal.{u}) :=
  Order.cof (SmallSubset (Set (Pos μ)) κ)

theorem whole_graph_lower {μ κ q : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hm : μ < κ)
    (H : WholeStarExternal μ κ q ((by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans hμ)) :
    WholeMinimum μ κ ≤ q := by
  apply (orderCof_le_iff_cofinalAt _).mpr
  exact catalog_lower (treeFamily μ hμ) (hμ.trans hm.le) hm _ q H

theorem whole_forest_lower {μ κ q : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hm : μ < κ)
    (H : WholeForestCover μ κ q) : WholeMinimum μ κ ≤ q := by
  let h₂ : 2 ≤ μ := (by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans hμ
  let C := treeFamily μ hμ
  let g (S : SmallSubset (Set (Pos μ)) κ) := familyGuest C S (hμ.trans hm.le) hm h₂
  let f (S : SmallSubset (Set (Pos μ)) κ) : ForestCode κ := by
    refine ⟨(g S).val,?_⟩
    let e := GraphCode.normalIso (Tex C S) (sum_size C S (hμ.trans hm.le) hm.le)
    exact induced_cycleFree (sigma_cycleFree _ (fun i : S.val => C.forest i.val)) e.symm.toEmbedding
  apply (orderCof_le_iff_cofinalAt _).mpr
  apply cofinalAt_of_coding f (fun B => readHostTypes C B.val.val) ?_ q H
  intro S B h
  exact guest_sub_hostTypes C S (hμ.trans hm.le) hm h₂ B.val.val h

theorem whole_minimum_one {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : ℵ₀ ≤ κ) :
    WholeMinimum μ κ ≤ 1 ↔ 2 ^ μ ≤ κ := by
  have hN : 1 ≤ (κ : Cardinal.{u}) := (by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hκ
  let _ : Nonempty (SmallSubset (Set (Pos μ)) κ) := ⟨⟨∅,by simp⟩⟩
  unfold WholeMinimum
  rw [show (Order.cof (SmallSubset (Set (Pos μ)) κ) ≤ 1) ↔
     Order.cof (SmallSubset (Set (Pos μ)) κ) = 1 from
      ⟨fun h => h.antisymm (Cardinal.one_le_iff_ne_zero.mpr Order.cof_ne_zero),fun h => h.le⟩,
    Order.cof_eq_one_iff,← fans_count hμ]
  constructor
  · rintro ⟨X,hX⟩
    have he : X.val = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact hX ⟨{x},(Cardinal.mk_singleton x).trans_le hN⟩ (Set.mem_singleton x)
    have hh := X.property
    rw [he,Cardinal.mk_univ] at hh
    exact hh
  · intro h
    exact ⟨⟨Set.univ,Cardinal.mk_univ.trans_le h⟩,fun x => Set.subset_univ _⟩

#print axioms whole_graph_lower
#print axioms whole_forest_lower
#print axioms whole_minimum_one
end
end IU.Root.BlockIncidence.WholeStar
