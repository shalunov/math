module
public import TameVector14
public import VectorIteration14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns Product14

/-- All rectangular mixed jets are bounded simultaneously for this entire
fixed family. Local regularity is relative, order 2r+1 suffices, and only the
vertical first slope has to be uniformly bounded before reparametrization. -/
theorem tame_vector_strong {b : Bool} (u : Scalar b) {I : Type} [Fintype I] {n : ℕ} [NeZero n]
    {F : (I → ℝ) → Set (Space 2)} (hF : Format b F)
    {f : (I → ℝ) → Space 2 → Space n} (hf : ∀ j, SliceGraph b (fun x v => f x v j))
    {r : ℕ} (hr : 0 < r) (P : ℕ) :
    ∃ K B : ℕ, ∀ x, (∀ v ∈ F x, inBox v) → (∀ v ∈ F x, inBox (f x v)) →
      (∀ j v, v ∈ F x → ∃ h : Space 2 → ℝ, ContDiffAt ℝ (2*r+1 : ℕ) h v ∧
        (fun w => f x w j) =ᶠ[𝓝[F x] v] h ∧ |SurfaceSigns.part h v 1| ≤ P) →
      StrongCover 2 r K B (f x '' F x) := by
  obtain ⟨W,hW,K,C,H⟩ := tame_vector u hF hf (r := 2*r) (by omega) (2*r+1) P
  obtain ⟨L,B,Q⟩ := VectorRow14.ambient_strong u hW r K C
  refine ⟨K*L,B,?_⟩
  intro x hx hv smooth
  apply Q
  · rintro z ⟨v,hv',rfl⟩;exact hv _ hv'
  apply H x hx hv
  simpa only [max_self] using smooth

theorem principal_log_vector {I : Type} [Fintype I] {n : ℕ} [NeZero n]
    (un : Local.Unary) {F : (I → ℝ) → Set (Space 2)} (hF : Format true F)
    {f : (I → ℝ) → Space 2 → Space n} (hf : ∀ j, SliceGraph true (fun x v => f x v j))
    {r : ℕ} (hr : 0 < r) (P : ℕ) :
    ∃ K B : ℕ, ∀ x, (∀ v ∈ F x, inBox v) → (∀ v ∈ F x, inBox (f x v)) →
      (∀ j v, v ∈ F x → ∃ h : Space 2 → ℝ, ContDiffAt ℝ (2*r+1 : ℕ) h v ∧
        (fun w => f x w j) =ᶠ[𝓝[F x] v] h ∧ |SurfaceSigns.part h v 1| ≤ P) →
      StrongCover 2 r K B (f x '' F x) :=
  tame_vector_strong (of_unary un) hF hf hr P
end EAC.ResultI.Count.HP.Uniform.Trace14
end
