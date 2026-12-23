module
public import ForestMenuCoverExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar
open OrdinaryBlocks MenuNormalization ForestMenus ForestHost
noncomputable section
variable {V : Type u} {G : SimpleGraph V} {m κ q : Cardinal.{u}}

theorem bridge_shape_at {G : SimpleGraph V} (hm : 2 ≤ m) :
    Shape G bridgePalette m ↔ CycleFree G := by
  constructor
  · intro h
    apply forests_shape.mp
    intro K hK
    have hs : Cardinal.mk K.support ≤ 2 := (h K hK).1
    have hv (x : V) : valency K x ≤ 2 :=
      (Cardinal.mk_le_mk_of_subset (fun _ (hy : K.Adj _ _) => hy.right_mem_support)).trans hs
    exact ⟨hs,fun _ => hs,fun x _ =>
      ⟨hs.trans (le_max_left 2 (valency G x)),fun hd => (hv x).trans_lt hd⟩⟩
  · intro h K hK
    have hs := forest_nonsep_small h hK.1 hK.2.1
    have hv (x : V) : valency K x ≤ m :=
      (Cardinal.mk_le_mk_of_subset (fun _ (hy : K.Adj _ _) => hy.right_mem_support)).trans (hs.trans hm)
    exact ⟨hs,fun _ => hs.trans hm,fun x _ =>
      ⟨(hs.trans hm).trans (le_max_left m (valency G x)),fun hd => (hv x).trans_lt hd⟩⟩

def ForestAtCutCover (m κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (A B : ForestCode κ) => MenuEmb A.val.val.graph B.val.val.graph m) q

theorem bridge_cover_at (hm : 2 ≤ m) :
    MenuInternalCover bridgePalette m κ q ↔ ForestAtCutCover m κ q := by
  let toForest (G : Guest bridgePalette m κ) : ForestCode κ :=
    ⟨G.val,(bridge_shape_at hm).mp G.property⟩
  let fromForest (F : ForestCode κ) : Guest bridgePalette m κ :=
    ⟨F.val,(bridge_shape_at hm).mpr F.property⟩
  constructor
  · exact cofinalAt_of_coding fromForest toForest (fun _ _ h => h) q
  · exact cofinalAt_of_coding toForest fromForest (fun _ _ h => h) q

#print axioms bridge_cover_at
end
end IU.Root.BlockIncidence.WholeStar
