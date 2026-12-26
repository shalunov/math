module
public import UniformArrayPackingExact
public import JointGroupsBinaryGraphExact
public import JointGroupsLocalBitArrayExact
public import Mathlib.SetTheory.Cardinal.Continuum

/-! The ground-model step of §16.3.6. All graphs, tables, array covers
and square label functions here are those of §§15.5 and 15.6. -/

@[expose] public section
namespace IU.Model1636

open scoped Cardinal
open IU.Root IU.Root.Ch17.JointGroups IU.Root.Packing

universe u

/-- Taking a universal induced graph to a table preserves a singleton budget.
The two embeddings supplied by the public bipartite conversion are separate. -/
theorem graph_bit_cover {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (G : GraphCode κ)
    (hu : ∀ H : GraphCode κ, Nonempty (H.graph ↪g G.graph)) :
    ArrayCover 2 κ κ Bitslot.{u} 1 := by
  apply tableCover_to_array_cover
  exact ⟨{graphTable G}, (Cardinal.mk_singleton _).le, fun T =>
    ⟨graphTable G, Set.mem_singleton _, tableGraph_to_graphTable hκ T G (hu _)⟩⟩

/-- Unpack the budget. It matters that all input squares have one and the
same receiver in the realization step. -/
theorem one_square {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (h : ArrayCover 2 κ κ (Slot κ) 1) :
    ∃ F : IU.Root.Packing.Array 2 κ (Slot κ), ∀ A : IU.Root.Packing.Array 2 κ (Slot κ), ArrayReceives A F := by
  obtain ⟨S, hs, cov⟩ := h
  obtain ⟨F, hF, _⟩ := cov (fun _ => zeroSlot hκ)
  refine ⟨F, fun A => ?_⟩
  obtain ⟨D, hD, hd⟩ := cov A
  exact (Cardinal.mk_le_one_iff_set_subsingleton.mp hs hD hF) ▸ hd

/-- First use ℵ₀ copies of one axis for ℵ₁ colors, then use the
successor palette cover to reach ℵ₂. -/
theorem pack_square (hp : (ℵ_ 2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 2)
    (hb : ArrayCover 2 (ℵ_ 2) (ℵ_ 2) Bitslot.{0} 1) :
    ∃ F : IU.Root.Packing.Array 2 (ℵ_ 2) (Slot (ℵ_ 2 : Cardinal.{0})),
      ∀ A : IU.Root.Packing.Array 2 (ℵ_ 2) (Slot (ℵ_ 2 : Cardinal.{0})), ArrayReceives A F := by
  have hν : ℵ₀ ≤ (ℵ_ 1 : Cardinal.{0}) := Cardinal.aleph0_le_aleph _
  have hκ : ℵ₀ ≤ (ℵ_ 2 : Cardinal.{0}) := Cardinal.aleph0_le_aleph _
  have htwo : 2 ≤ (ℵ_ 1 : Cardinal.{0}) :=
    (Cardinal.natCast_le_aleph0 (n := 2)).trans hν
  have hcolors : (ℵ_ 1 : Cardinal.{0}) ≤ 2 ^ (ℵ₀ : Cardinal.{0}) :=
    Cardinal.aleph_one_le_continuum
  have small := (color_pack_bits le_rfl hκ hκ hκ hp htwo hcolors 1).mpr hb
  have hs : Order.succ (ℵ_ 1 : Cardinal.{0}) = ℵ_ 2 := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two]
  have hcov := paletteCover_successor hν hs.ge hs.le
  have full := (palette_cover_recode le_rfl hκ le_rfl hν (Order.le_succ _) hcov 1).mpr small
  rw [hs] at full
  exact one_square hκ full

/-- Ground input for the square pattern of §16.3.3. -/
theorem ground_square (hp : (ℵ_ 2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 2)
    (G : GraphCode (ℵ_ 2 : Cardinal.{0}))
    (hu : ∀ H : GraphCode (ℵ_ 2 : Cardinal.{0}), Nonempty (H.graph ↪g G.graph)) :
    ∃ F : IU.Root.Packing.Array 2 (ℵ_ 2) (Slot (ℵ_ 2 : Cardinal.{0})),
      ∀ A : IU.Root.Packing.Array 2 (ℵ_ 2) (Slot (ℵ_ 2 : Cardinal.{0})), ArrayReceives A F :=
  pack_square hp (graph_bit_cover (Cardinal.aleph0_le_aleph _) G hu)

#print axioms graph_bit_cover
#print axioms one_square
#print axioms pack_square
#print axioms ground_square

end IU.Model1636
