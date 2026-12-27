import Assembly

/-!
# Receiver for the two clauses of §17.9.5

The inputs use families of actual groups with their topologies and
complete metric and Banach witnesses. The separate Boolean case is
redundant because the prime clause includes two.
-/

namespace FixedCardinal
open Cardinal Topology ClarksonHost
open InvariantsUniversality.FamilyLeftCompletion
open scoped Topology
universe u

def ReceiverFamily {I : Type u} (H : I → Type u) [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] (κ : Cardinal.{u}) : Prop :=
  #I < 2 ^ κ ∧ ∀ i, WeightBound (H i) κ ∧
    (TopologicalSpace.MetrizableSpace (H i) ∨
      ∀ U ∈ 𝓝 (1 : H i), ∃ V ∈ 𝓝 (1 : H i), V ⊆ U ∧
        ∀ a x : H i, x ∈ V → a * x * a⁻¹ ∈ V)

/-- §17.9.5 in the universe in which the list is tested.
This is an explicit premise. -/
structure PrintedOmission (κ θ : Cardinal.{u}) : Prop where
  elementary : ∀ (I : Type u) (H : I → Type u)
      [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)],
      ReceiverFamily H κ → ∀ q : ℕ, Nat.Prime q →
      ∃ (A : Type u) (_ : CommGroup A) (_ : MetricSpace A),
        IsTopologicalGroup A ∧ CompleteSpace A ∧ WeightBound A θ ∧
        (∀ x : A, x ^ q = 1) ∧ ∀ i (f : A →* H i), ¬ IsEmbedding f
  banach : ∀ (I : Type u) (H : I → Type u)
      [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)],
      ReceiverFamily H κ → ∀ p : ℝ, 2 < p →
      ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
        CompleteSpace V ∧ (∃ S : Set V, Dense S ∧ #↥S ≤ θ) ∧ RealClarkson p V ∧
        ∀ i (f : Multiplicative V →* H i), ¬ IsEmbedding f

theorem PrintedOmission.project {κ θ : Cardinal.{u}} (h : PrintedOmission κ θ) :
    Omission κ θ := by
  constructor
  · intro I H hn he q hq
    obtain ⟨A, g, m, t, _, hw, hx, hmiss⟩ :=
      h.elementary I (fun i => (H i).X) ⟨hn, he⟩ q hq
    let G : TGroup := { X := A }
    exact ⟨G, ⟨hw, (inferInstance : TopologicalSpace.MetrizableSpace A),
      fun x y => mul_comm (G := A) x y⟩, hx, fun i ⟨f,hf⟩ => hmiss i f hf⟩
  · intro I H hn he p hp
    obtain ⟨V, g, m, c, hd, hl, hmiss⟩ := h.banach I (fun i => (H i).X) ⟨hn, he⟩ p hp
    let G : Banach := { X := V }
    exact ⟨G, ⟨hd, hl⟩, fun i ⟨f,hf⟩ => hmiss i f hf⟩

theorem from_printed_omission
    (h : PrintedOmission fixedK.{u} fixedTheta) :
    Negative fixedK.{u} ∧ ExactLists fixedK.{u} :=
  extension_conclusions h.project

end FixedCardinal
