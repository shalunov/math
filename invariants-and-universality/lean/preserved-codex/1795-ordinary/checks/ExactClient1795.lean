import Assembly1795

/-! Fresh clients of the imported endpoint. -/
namespace IU179.Client
open Cardinal TopologicalSpace Topology
open scoped Ordinal
universe u
variable {κ θ : Cardinal.{u}} {I : Type u} (H : I → Type u)
  [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]

theorem literal (hc : κ = 𝔠) (faces : FaceNumbers κ θ)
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
      ∀ i, ¬ ∃ f : Multiplicative E →* H i, IsEmbedding f) :=
  guestsOfComparison hc faces.lower hI hW hH

theorem jump (hc : (ℵ_ (ω_ 1) : Cardinal.{u}) = 𝔠)
    (faces : FaceNumbers.{u} (ℵ_ (ω_ 1)) (ℵ_ ω))
    (hI : #I < 2 ^ (ℵ_ (ω_ 1))) (hW : ∀ i, WeightAtMost (H i) (ℵ_ (ω_ 1)))
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) :
    FullOmission H (ℵ_ (ω_ 1)) (ℵ_ ω) ∧ Guests1795 H (ℵ_ ω) :=
  (jump1795OfOrdinary hc faces H hW hH).2 hI

theorem transfer (Θ : Type u) (ht : #Θ < κ)
    (hc : κ = 𝔠) (faces : FaceNumbers κ (#Θ)) (hI : #I < 2 ^ κ)
    (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) :
    FullOmission H κ (#Θ) ∧ Guests1795 H (#Θ) :=
  (transfer1795OfOrdinary Θ ht hc faces H hW hH).2 hI

/-- Independently consume the quantitative result, including on an
empty index type or an index cardinal without regularity assumptions. -/
theorem everyChoice (hc : κ = 𝔠) (faces : FaceNumbers κ θ) (ht : θ ≤ κ)
    (hI : #I < 2 ^ κ) (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) :
    Guests1795 H θ :=
  guests1795_iff.mpr ((fullOmission hc ht faces hI hW hH).guests
    (faces.lower.infiniteBound hc))

end IU179.Client
