import IU991Typical
import IU991Palette

/-! Theorem 9.9.1, Source/InvariantChoice.tex 2485–2488.
Apply Fubini at the comparison depth to the countable empty-tuple palette. -/
namespace InvariantsUniversality.StructuralCollision
open Set MeasureTheory HomogeneousHost.Scott

/-- Choose one representative in each named cell met by the conull
set of good first coordinates. Almost every second coordinate agrees
in isomorphism type with the representative of its own cell. -/
theorem orbit_supported (η : Measure Diagram) [IsFiniteMeasure η] (h : CountableOrbitLaw η) :
    ∃ S : Set IsoType, S.Countable ∧ ∀ᵐ M ∂η, typeOfDiagram M ∈ S := by
  obtain ⟨κ,hκ,hw,ht⟩ := typical η
  obtain ⟨f,_,⟨S,hS,hs⟩,D,_,hd,hf⟩ := empty_palette h (⊤ : WithTop κ)
  let good (M : Diagram) := ∀ᵐ N ∂η,
    Approx (⊤ : WithTop κ) M [] N [] → Isomorphic M N
  have hg : ∀ᵐ M ∂η, good M := Measure.ae_ae_of_ae_prod ht
  let C := {c : ℝ | c ∈ S ∧ ∃ M ∈ D, f M = c ∧ good M}
  have hc : C.Countable := hS.mono fun _ h => h.1
  let : Countable C := hc.to_subtype
  have exists_rep (c : C) : ∃ M ∈ D, f M = c.val ∧ good M := c.property.2
  choose rep hD he hgood using exists_rep
  refine ⟨range (fun c : C => typeOfDiagram (rep c)), countable_range _, ?_⟩
  have hall : ∀ᵐ N ∂η, ∀ c : C,
      Approx (⊤ : WithTop κ) (rep c) [] N [] → Isomorphic (rep c) N :=
    ae_all_iff.mpr hgood
  filter_upwards [hs, hd, hg, hall] with N hNS hND hNG hN
  let c : C := ⟨f N,hNS,N,hND,rfl,hNG⟩
  exact ⟨c, same_type.mpr (hN c ((hf _ (hD c) _ hND).mp (he c)))⟩

#print axioms orbit_supported
end InvariantsUniversality.StructuralCollision
