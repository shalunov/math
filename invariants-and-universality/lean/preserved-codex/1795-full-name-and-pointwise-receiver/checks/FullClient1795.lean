import Source1795

/-! Literal ordinary interpretation. The Boolean support on the left
has the exact characterization dataAt. No transfer is postulated. -/
namespace IU1795.Full.Client
open Cardinal IU179 TopologicalSpace Topology
open scoped Ordinal
universe u
variable {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]

theorem literal (Ω : Type u) (T : Obj Ω) (κ q : Cardinal.{u})
    (hI : #I < q) (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) :
    dataValue κ q T ≤ {w : Ω | HostNames w H κ (sizeAt w T) ∧
    (∃ (B : Type u) (_g : NormedAddCommGroup B),
      CompleteSpace B ∧ MetrizableSpace B ∧ IsTopologicalAddGroup B ∧
      (∀ x : B, x + x = 0) ∧ WeightAtMost B (sizeAt w T) ∧
      ∀ i, ¬ ∃ f : Multiplicative B →* H i, IsEmbedding f) ∧
    (∀ q : ℕ, q.Prime → ∃ (G : Type u) (_g : NormedAddCommGroup G),
      CompleteSpace G ∧ MetrizableSpace G ∧ IsTopologicalAddGroup G ∧
      AddMonoid.exponent G = q ∧ (∀ x : G, q • x = 0) ∧ WeightAtMost G (sizeAt w T) ∧
      ∀ i, ¬ ∃ f : Multiplicative G →* H i, IsEmbedding f) ∧
    (∀ p : ℝ, 2 < p → ∃ (E : Type u) (_g : NormedAddCommGroup E) (_s : NormedSpace ℝ E),
      CompleteSpace E ∧ MetrizableSpace E ∧ IsTopologicalAddGroup E ∧
      (∃ s : Set E, Dense s ∧ #s ≤ (sizeAt w T)) ∧ WeightAtMost E (sizeAt w T) ∧
      (∀ x y : E, ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
        (‖x‖ ^ p + ‖y‖ ^ p) / 2) ∧ UniformConvexSpace E ∧
      ∀ i, ¬ ∃ f : Multiplicative E →* H i, IsEmbedding f)} := by
  intro w h
  obtain ⟨eq,rfl,_,faces⟩ := (dataAt w T κ q).mp h
  exact ⟨(guestValue Ω T κ _ hI hW hH h).1,printedOfFaceNumbers eq faces H hI hW hH⟩

theorem jump (Ω : Type u)
    (hI : #I < 2 ^ (ℵ_ (ω_ 1) : Cardinal.{u}))
    (hW : ∀ i, WeightAtMost (H i) (ℵ_ (ω_ 1)))
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) :
    dataValue (ℵ_ (ω_ 1)) (2 ^ (ℵ_ (ω_ 1))) (IU1794.Extension.ord (Set Ω) (ℵ_ ω)) ≤
      {w : Ω | HostNames w H (ℵ_ (ω_ 1)) (ℵ_ ω) ∧ Guests1795 H (ℵ_ ω)} := by
  intro w h
  have hh := guestValue Ω (IU1794.Extension.ord (Set Ω) (ℵ_ ω)) _ _ hI hW hH h
  exact sizeOrdinal w (ℵ_ ω) ▸ hh

theorem transfer (Ω Θ : Type u) (κ q : Cardinal.{u})
    (hI : #I < q) (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) :
    dataValue κ q (IU1794.checkedCarrier (Set Ω) Θ) ≤
      {w : Ω | HostNames w H κ (#Θ) ∧ Guests1795 H (#Θ)} := by
  intro w h
  have hh := guestValue Ω (IU1794.checkedCarrier (Set Ω) Θ) κ q hI hW hH h
  exact sizeChecked w Θ ▸ hh

end IU1795.Full.Client
