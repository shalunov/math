import GuestCompletion
import BlockClarkson
import ClarksonCompletion

/-! The normed real vector space is an actual metric completion. Its
topological group is tested against arbitrary, possibly nonabelian hosts. -/
noncomputable section
namespace IU179
universe u
open Cardinal UniformSpace UniformSpace.Completion TopologicalSpace

variable {θ : Cardinal.{u}} {I : Type u} (H : I → Type u)
  [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

def BanachGuest (θ : Cardinal.{u}) (p : ℝ) : Prop :=
  ∃ (E : Type u) (_g : NormedAddCommGroup E) (_s : NormedSpace ℝ E),
    CompleteSpace E ∧ MetrizableSpace E ∧ IsTopologicalAddGroup E ∧
    (∃ s : Set E, Dense s ∧ #s ≤ θ) ∧ WeightAtMost E θ ∧
    (∀ x y : E, ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
      (‖x‖ ^ p + ‖y‖ ^ p) / 2) ∧ UniformConvexSpace E ∧ ∀ i, Omits (H i) E

theorem banachGuestOfTables (hθ : ℵ₀ ≤ θ) (T : Tables.{u}) (hT : #T.Coord ≤ θ)
    (p : ℝ) (hp : 2 < p)
    (h : ∀ {E : Type u} [NormedAddCommGroup E], ∀ v : T.Coord → E,
      Records T p v → ∀ i, Omits (H i) E) : BanachGuest H θ p := by
  let _ := realNorm T.allowed T.single T.scale T.scale_pos p hp
  let _ := realSpace T.allowed T.single T.scale T.scale_pos p hp
  let A := T.Coord →₀ ℝ
  let E := Completion A
  have hc := clarksonCompletion hp
    (realClarkson T.allowed T.down T.single T.scale T.scale_pos p hp)
  have hd : ∃ s : Set E, Dense s ∧ #s ≤ θ :=
    densityFromSingles hθ hT (toComplₗᵢ (𝕜 := ℝ) (E := A)).toLinearMap denseRange_coe
  obtain ⟨s,hs,hsc⟩ := hd
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨s,hs,hsc⟩, weightFromDense hθ hs hsc, hc, clarksonUniformConvex hp hc,
    h _ (T.realRecords p hp).completion⟩

end IU179
#print axioms IU179.banachGuestOfTables
