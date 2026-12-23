module
public import AntonyanFixedFlipGroupExact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Algebra.Group.ContinuousInv
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section
universe u

namespace InvariantsUniversality.OmittedGroup.Metric
open IU.FixedGroupHosts
open Set Topology TopologicalSpace Filter
open scoped Cardinal

theorem dense_set_of_small_basis {X : Type u} [Nonempty X] [TopologicalSpace X]
    {tau : Cardinal.{u}} (hW : WeightAtMost X tau) :
    ∃ D : Set X, Dense D ∧ #D ≤ tau := by
  classical
  obtain ⟨B, hB, hcard⟩ := hW
  let choosePoint (U : B) : X :=
    if h : (U.val : Set X).Nonempty then h.choose else Classical.choice ‹Nonempty X›
  refine ⟨Set.range choosePoint, dense_iff_inter_open.mpr ?_, Cardinal.mk_range_le.trans hcard⟩
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨W, hWB, hxW, hsub⟩ := hB.exists_subset_of_mem_open hx hU
  let W' : B := ⟨W, hWB⟩
  have hw : W.Nonempty := ⟨x, hxW⟩
  have hchoose : choosePoint W' ∈ W := by
    change (if h : W.Nonempty then h.choose else Classical.choice ‹Nonempty X›) ∈ W
    rw [dite_eq_left hw]
    exact hw.choose_spec
  exact ⟨choosePoint W', hsub hchoose, ⟨W', rfl⟩⟩

theorem metrizable_card_of_small_basis {X : Type u} [Nonempty X] [TopologicalSpace X]
    [MetrizableSpace X] {tau : Cardinal.{u}} (hW : WeightAtMost X tau) : #X ≤ tau ^ ℵ₀ := by
  classical
  obtain ⟨D, hD, hcard⟩ := dense_set_of_small_basis hW
  have hs (x : X) : ∃ f : ℕ → D, Tendsto (fun n => (f n).val) atTop (𝓝 x) := by
    obtain ⟨f, hf, hfx⟩ := mem_closure_iff_seq_limit.mp (hD x)
    exact ⟨fun n => ⟨f n, hf n⟩, hfx⟩
  let f (x : X) : ℕ → D := (hs x).choose
  have hf : Function.Injective f := by
    intro x y h
    apply tendsto_nhds_unique (hs x).choose_spec
    change Tendsto (fun n : ℕ => (f x n).val) atTop (𝓝 y)
    rw [h]
    exact (hs y).choose_spec
  calc
    #X ≤ #(ℕ → D) := Cardinal.mk_le_of_injective hf
    _ = #D ^ ℵ₀ := by simp
    _ ≤ tau ^ ℵ₀ := Cardinal.power_le_power_right hcard

theorem metrizable_card_of_weight_le_continuum {X : Type u} [Nonempty X] [TopologicalSpace X]
    [MetrizableSpace X] (hX : WeightAtMost X (Cardinal.continuum : Cardinal.{u})) :
    #X ≤ (Cardinal.continuum : Cardinal.{u}) := by
  apply (metrizable_card_of_small_basis hX).trans
  rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]

theorem discrete_weight_is_cardinal (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    WeightExactly X (#X) := by
  classical
  constructor
  · refine ⟨Set.range (fun x : X => ({x} : Set X)), ?_, Cardinal.mk_range_le⟩
    convert isTopologicalBasis_singletons X using 1
    ext s
    exact ⟨fun ⟨x, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩
  · intro nu hnu
    rintro ⟨B, hB, hcard⟩
    have hb (x : X) : ({x} : Set X) ∈ B := by
      obtain ⟨U, hU, hxu, hsub⟩ := hB.exists_subset_of_mem_open (Set.mem_singleton x)
        (isOpen_discrete ({x} : Set X))
      have hu : U = {x} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hxu)
      rwa [hu] at hU
    have hinj : Function.Injective (fun x : X => (⟨{x}, hb x⟩ : B)) :=
      fun _ _ h => Set.singleton_injective (congrArg Subtype.val h)
    exact hnu.not_ge ((Cardinal.mk_le_of_injective hinj).trans hcard)

end InvariantsUniversality.OmittedGroup.Metric

#print axioms InvariantsUniversality.OmittedGroup.Metric.metrizable_card_of_weight_le_continuum
#print axioms InvariantsUniversality.OmittedGroup.Metric.discrete_weight_is_cardinal
