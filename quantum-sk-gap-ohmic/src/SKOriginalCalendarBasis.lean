module

public import SKOriginalCalendarAction

@[expose] public section


noncomputable section
open Set Filter Finset
open scoped InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

private theorem spinAfter_even' (s : Bool) {n : ℕ} (h : Even n) : spinAfter s n=s := by
  obtain ⟨m,hm⟩ := h
  rw [show n=2*m by omega,spinAfter_two_mul]

/-- The actual original calendar matrix diagonal in every occupation
equals the physical spatial accumulated matrix action exactly. Odd words
have no original diagonal term. The same physical mode, sign and elapsed
clock are retained. -/
theorem original_calendar_occupation_matrix {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (s : Bool) (d : ℕ→{t : ℝ // 0<t})
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z, U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (u : FiniteBathFock J) (n : ℕ) :
    ⟪originalSpinPlace s u,originalCalendarWord Ω g hΩ Γ d (originalSpinPlace s u) n⟫_ℝ =
      if Even n then
        (Γ^n*Real.exp ((∑ i∈range (n+1), (d i : ℝ))*zeroPoint Ω)) *
          ⟪U u,physicalCalendarWord Ω g hΩ s d (U u) n⟫_ℝ
      else 0 := by
  rw [original_calendar_action hΩ Γ g s d U hU,real_inner_smul_right,originalSpinPlace_inner]
  by_cases h : Even n
  · rw [if_pos h,spinAfter_even' s h,if_pos rfl,←U.inner_map_map u,U.apply_symm_apply]
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [if_neg h,spinAfter_odd s ho]
    cases s <;> simp

/-- Literal trace coefficient comparison. The stronger summability/trace
exchange is handled separately, not inferred from the totalized tsum. -/
theorem original_calendar_occupation_trace {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (s : Bool) (d : ℕ→{t : ℝ // 0<t})
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z, U (finiteFockCoherent z)=finiteSpatialLp hΩ z) (n : ℕ) :
    (∑' q : J→ℕ, ⟪originalSpinPlace s (lp.single 2 q 1),
      originalCalendarWord Ω g hΩ Γ d (originalSpinPlace s (lp.single 2 q 1)) n⟫_ℝ) =
      if Even n then
        (Γ^n*Real.exp ((∑ i∈range (n+1), (d i : ℝ))*zeroPoint Ω)) *
          ∑' q : J→ℕ, ⟪U (lp.single 2 q 1),physicalCalendarWord Ω g hΩ s d (U (lp.single 2 q 1)) n⟫_ℝ
      else 0 := by
  simp_rw [original_calendar_occupation_matrix hΩ Γ g s d U hU]
  split
  · rw [tsum_mul_left]
  · rw [tsum_zero]

#print axioms original_calendar_occupation_matrix
#print axioms original_calendar_occupation_trace
end SK.PhysicalRenewal.Mehl
