import TraceArrays1795
import TraceAudit1795

/-! Literal client for the reduction with decoder arrays alone. -/
namespace IU1795.Client
open Filter Cardinal IU179 IU1794 IU1794.Extension Topology TopologicalSpace
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

theorem arrayLiteral (ht : IU1631.Result B κ) (hk : κ.IsSingular) (hs : κ.IsStrongLimit)
    (hc : ℵ₀ < κ.ord.cof) :
    ∃ D : Arity.{u} → Type u, ∀ᶠ M in club, ∀ G : Generic M B,
    Model G κ (theta κ.ord.cof) → InternalSize G (Cantor B) κ →
    Conclusion G κ (theta κ.ord.cof) → (∀ n, BankGraphs G κ (D n)) →
    ∀ {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)],
    #I < 2 ^ size M κ → (∀ i, WeightAtMost (H i) (size M κ)) →
    (∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) →
    (∃ (B : Type u) (_g : NormedAddCommGroup B),
      CompleteSpace B ∧ MetrizableSpace B ∧ IsTopologicalAddGroup B ∧
      (∀ x : B, x + x = 0) ∧ WeightAtMost B (size M (theta κ.ord.cof)) ∧
      ∀ i, ¬ ∃ f : Multiplicative B →* H i, IsEmbedding f) ∧
    (∀ q : ℕ, q.Prime → ∃ (G : Type u) (_g : NormedAddCommGroup G),
      CompleteSpace G ∧ MetrizableSpace G ∧ IsTopologicalAddGroup G ∧
      AddMonoid.exponent G = q ∧ (∀ x : G, q • x = 0) ∧ WeightAtMost G (size M (theta κ.ord.cof)) ∧
      ∀ i, ¬ ∃ f : Multiplicative G →* H i, IsEmbedding f) ∧
    (∀ p : ℝ, 2 < p → ∃ (E : Type u) (_g : NormedAddCommGroup E) (_s : NormedSpace ℝ E),
      CompleteSpace E ∧ MetrizableSpace E ∧ IsTopologicalAddGroup E ∧
      (∃ s : Set E, Dense s ∧ #s ≤ (size M (theta κ.ord.cof))) ∧ WeightAtMost E (size M (theta κ.ord.cof)) ∧
      (∀ x y : E, ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
        (‖x‖ ^ p + ‖y‖ ^ p) / 2) ∧ UniformConvexSpace E ∧
      ∀ i, ¬ ∃ f : Multiplicative E →* H i, IsEmbedding f) := by
  obtain ⟨D,h⟩ := arrayBridge ht hk hs hc
  refine ⟨D,?_⟩
  filter_upwards [h] with M f G m r c banks I H _ _ _ _ hI hW hH
  obtain ⟨eq,_,faces,_⟩ := (f G m r c).2.2 banks
  exact printedOfFaceNumbers eq faces H hI hW hH

end IU1795.Client
