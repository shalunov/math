import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Sets.VietorisTopology

open Set MeasureTheory TopologicalSpace

namespace InvariantsUniversality.InvariantChoice.Concentration1021

/-- In the actual Vietoris topology, closed-hit tests suffice to read
a compact-valued field, including its empty sections. -/
theorem measurable_vietoris_of_closed_hits_1021
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    (K : X → Compacts Y)
    (hClosed : ∀ F : Set Y, IsClosed F →
      MeasurableSet {x | ((K x : Set Y) ∩ F).Nonempty}) :
    @Measurable X (Compacts Y) _ (borel (Compacts Y)) K := by
  have hOpen (U : Set Y) (hU : IsOpen U) :
      MeasurableSet {x | ((K x : Set Y) ∩ U).Nonempty} := by
    obtain ⟨V,hV,hEq⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
    have hUnion : U = ⋃ n,(V n)ᶜ := by
      have hc := congrArg Set.compl hEq
      change (Uᶜ)ᶜ = (⋂ n, V n)ᶜ at hc
      rwa [compl_compl, compl_iInter] at hc
    have hSet : {x | ((K x : Set Y) ∩ U).Nonempty} =
        ⋃ n,{x | ((K x : Set Y) ∩ (V n)ᶜ).Nonempty} := by
      ext x
      constructor
      · rintro ⟨y,hy,hyU⟩
        obtain ⟨n,hn⟩ := mem_iUnion.mp (hUnion ▸ hyU)
        exact mem_iUnion.mpr ⟨n,y,hy,hn⟩
      · intro hx
        obtain ⟨n,y,hy,hn⟩ := mem_iUnion.mp hx
        exact ⟨y,hy,by rw [hUnion]; exact mem_iUnion.mpr ⟨n,hn⟩⟩
    rw [hSet]
    exact MeasurableSet.iUnion (fun n => hClosed _ (hV n).isClosed_compl)
  have hSubset (U : Set Y) (hU : IsOpen U) :
      MeasurableSet {x | (K x : Set Y) ⊆ U} := by
    have hSet : {x | (K x : Set Y) ⊆ U} =
        {x | ((K x : Set Y) ∩ Uᶜ).Nonempty}ᶜ := by
      ext x
      change (K x : Set Y) ⊆ U ↔ ¬ ((K x : Set Y) ∩ Uᶜ).Nonempty
      constructor
      · rintro h ⟨y,hy,hny⟩
        exact hny (h hy)
      · intro h y hy
        by_contra hn
        exact h ⟨y,hy,hn⟩
    rw [hSet]
    exact (hClosed _ hU.isClosed_compl).compl
  rw [Compacts.isTopologicalBasis.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro V ⟨u,⟨hu,hU⟩,rfl⟩
  have hSub := hSubset (⋃₀ u) (isOpen_sUnion fun U h => hU U h)
  have hHits : MeasurableSet (⋂ U ∈ u, {x | ((K x : Set Y) ∩ U).Nonempty}) :=
    MeasurableSet.biInter hu.countable (fun U h => hOpen U (hU U h))
  convert hSub.inter hHits using 1
  ext x
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]

#print axioms measurable_vietoris_of_closed_hits_1021

end InvariantsUniversality.InvariantChoice.Concentration1021
