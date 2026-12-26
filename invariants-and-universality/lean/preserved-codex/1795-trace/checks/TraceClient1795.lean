import TraceBoundary1795

/-! Standalone import check at the public receiver's full telescope. -/
namespace IU1795.Client
open Cardinal IU179 IU1794 IU1794.Extension Topology TopologicalSpace
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

theorem literal (s : Slice G κ θ) (graph : ExternalGraphs G κ θ)
    {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (hI : #I < 2 ^ size M κ) (hW : ∀ i, WeightAtMost (H i) (size M κ))
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) :
    (∃ (B : Type u) (_g : NormedAddCommGroup B),
      CompleteSpace B ∧ MetrizableSpace B ∧ IsTopologicalAddGroup B ∧
      (∀ x : B, x + x = 0) ∧ WeightAtMost B (size M θ) ∧
      ∀ i, ¬ ∃ f : Multiplicative B →* H i, IsEmbedding f) ∧
    (∀ q : ℕ, q.Prime → ∃ (G : Type u) (_g : NormedAddCommGroup G),
      CompleteSpace G ∧ MetrizableSpace G ∧ IsTopologicalAddGroup G ∧
      AddMonoid.exponent G = q ∧ (∀ x : G, q • x = 0) ∧ WeightAtMost G (size M θ) ∧
      ∀ i, ¬ ∃ f : Multiplicative G →* H i, IsEmbedding f) ∧
    (∀ p : ℝ, 2 < p → ∃ (E : Type u) (_g : NormedAddCommGroup E) (_s : NormedSpace ℝ E),
      CompleteSpace E ∧ MetrizableSpace E ∧ IsTopologicalAddGroup E ∧
      (∃ s : Set E, Dense s ∧ #s ≤ (size M θ)) ∧ WeightAtMost E (size M θ) ∧
      (∀ x y : E, ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
        (‖x‖ ^ p + ‖y‖ ^ p) / 2) ∧ UniformConvexSpace E ∧
      ∀ i, ¬ ∃ f : Multiplicative E →* H i, IsEmbedding f) :=
  s.guests graph H hI hW hH

theorem cannotSupply (s : Slice G κ θ) (hm : M.Countable) :
    ¬ ExternalGraphs G κ θ ∧
    ¬ (size M κ = 𝔠 ∧ FaceNumbers (size M κ) (size M θ)) := by
  have h := (s.obstruction hm).1.ne
  exact ⟨fun g => h (s.inputs g).1,fun k => h k.1⟩

end IU1795.Client
