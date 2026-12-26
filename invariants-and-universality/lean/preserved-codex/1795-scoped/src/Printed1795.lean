import OneGuest1795
import FaceBound

/-! A fully expanded client of the imported theorem, with all guest
quantifiers and every embedding type visible. The unresolved §17.9.4
input is deliberately kept in the theorem signature. -/
namespace IU179
universe u
open Cardinal TopologicalSpace Topology

theorem printedOfFaceNumbers {κ θ : Cardinal.{u}} (hc : κ = 𝔠)
    (faces : FaceNumbers κ θ)
    {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (hI : #I < 2 ^ κ) (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) :
    (∃ (B : Type u) (_g : NormedAddCommGroup B),
      CompleteSpace B ∧ MetrizableSpace B ∧ IsTopologicalAddGroup B ∧
      (∀ x : B, x + x = 0) ∧ WeightAtMost B θ ∧
      ∀ i, ¬ ∃ f : Multiplicative B →* H i, IsEmbedding f) ∧
    (∀ q : ℕ, q.Prime → ∃ (G : Type u) (_g : NormedAddCommGroup G),
      CompleteSpace G ∧ MetrizableSpace G ∧ IsTopologicalAddGroup G ∧
      AddMonoid.exponent G = q ∧ (∀ x : G, q • x = 0) ∧ WeightAtMost G θ ∧
      ∀ i, ¬ ∃ f : Multiplicative G →* H i, IsEmbedding f) ∧
    (∀ p : ℝ, 2 < p → ∃ (E : Type u) (_g : NormedAddCommGroup E) (_s : NormedSpace ℝ E),
      CompleteSpace E ∧ MetrizableSpace E ∧ IsTopologicalAddGroup E ∧
      (∃ s : Set E, Dense s ∧ #s ≤ θ) ∧ WeightAtMost E θ ∧
      (∀ x y : E, ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
        (‖x‖ ^ p + ‖y‖ ^ p) / 2) ∧ UniformConvexSpace E ∧
      ∀ i, ¬ ∃ f : Multiplicative E →* H i, IsEmbedding f) := by
  obtain ⟨⟨B,g,hcB,hmB,htB,_,h2,hwB,hoB⟩,prim,real⟩ :=
    oneGuestOmitted H hc (faces.lower.infiniteBound hc) faces.lower hI hW hH
  exact ⟨⟨B,g,hcB,hmB,htB,fun x => (two_nsmul x).symm.trans (h2 x),hwB,hoB⟩,prim,real⟩

end IU179
#print axioms IU179.printedOfFaceNumbers
