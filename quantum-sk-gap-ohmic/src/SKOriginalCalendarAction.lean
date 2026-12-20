module

public import SKOriginalDiagonalHeatMatch

@[expose] public section


noncomputable section
open Set Filter Finset
open scoped InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*}

def spinAfter (s : Bool) : ℕ → Bool
  | 0 => s
  | n+1 => !(spinAfter s n)

theorem spinAfter_two_mul (s : Bool) (n : ℕ) : spinAfter s (2*n)=s := by
  induction n with
  | zero => rfl
  | succ n hn =>
      rw [show 2*(n+1)=2*n+1+1 by omega,spinAfter,spinAfter,hn]
      cases s <;> rfl

theorem spinAfter_odd (s : Bool) {n : ℕ} (h : Odd n) : spinAfter s n=(!s) := by
  obtain ⟨m,hm⟩ := h
  rw [show n=2*m+1 by omega,spinAfter,spinAfter_two_mul]

theorem spinFlip_place (s : Bool) (u : FiniteBathFock J) :
    SKFock.spinXLinear (originalSpinPlace s u)=originalSpinPlace (!s) u := by
  apply lp.ext
  funext q
  rcases q with ⟨r,p⟩
  rw [SKFock.spinX_at]
  change originalSpinPlace s u (!r,p)=originalSpinPlace (!s) u (r,p)
  rw [originalSpinPlace_at,originalSpinPlace_at]
  cases r <;> cases s <;> rfl

variable [Fintype J]

/-- Actual original fixed-calendar word: every segment has positive physical
length and every interior link has the actual transverse Pauli flip. -/
def originalCalendarWord (Ω g : J→ℝ) (hΩ : ∀j,0<Ω j) (Γ : ℝ)
    (d : ℕ→{t : ℝ // 0<t}) (u : SKFock.Fock J) : ℕ→SKFock.Fock J
  | 0 => realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
      (drivenEigenvalue_lower hΩ g) (d 0).property.le u
  | n+1 => realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
      (drivenEigenvalue_lower hΩ g) (d (n+1)).property.le
      (Γ • SKFock.spinXLinear (originalCalendarWord Ω g hΩ Γ d u n))

/-- Literal product of the physical driven Gaussian operators, without any
occupation coordinates or adjusted measurement clock. -/
def physicalCalendarWord (Ω g : J→ℝ) (hΩ : ∀j,0<Ω j) (s : Bool)
    (d : ℕ→{t : ℝ // 0<t}) (u : FiniteBathSpatial J) : ℕ→FiniteBathSpatial J
  | 0 => finiteDrivenHeatOp hΩ (d 0).property (physicalSpinForce Ω g s) u
  | n+1 => finiteDrivenHeatOp hΩ (d (n+1)).property (physicalSpinForce Ω g (spinAfter s (n+1)))
      (physicalCalendarWord Ω g hΩ s d u n)

/-- Exact fixed-calendar original-to-physical action, before trace and
calendar integration. All m flip factors and the total zero-point scalar
are present identically. -/
theorem original_calendar_action {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (s : Bool) (d : ℕ→{t : ℝ // 0<t})
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z, U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (u : FiniteBathFock J) (n : ℕ) :
    originalCalendarWord Ω g hΩ Γ d (originalSpinPlace s u) n =
      (Γ^n*Real.exp ((∑ i∈range (n+1), (d i : ℝ))*zeroPoint Ω)) •
        originalSpinPlace (spinAfter s n) (U.symm (physicalCalendarWord Ω g hΩ s d (U u) n)) := by
  induction n with
  | zero =>
    rw [originalCalendarWord,original_diagonal_heat_at_spin hΩ (d 0).property g s U hU]
    simp only [pow_zero,one_mul,show 0+1=1 by rfl,Finset.sum_range_one,spinAfter,physicalCalendarWord]
  | succ n hn =>
    rw [originalCalendarWord,hn]
    simp only [map_smul,spinFlip_place]
    rw [original_diagonal_heat_at_spin hΩ (d (n+1)).property g (!spinAfter s n) U hU,
      physicalCalendarWord,spinAfter,U.apply_symm_apply]
    simp only [smul_smul]
    congr 1
    have hs : (∑ i∈range (n+1+1), (d i : ℝ)) =
        (∑ i∈range (n+1), (d i : ℝ))+(d (n+1):ℝ) := Finset.sum_range_succ _ _
    rw [hs,pow_succ,add_mul,Real.exp_add]
    ring

#print axioms original_calendar_action
end SK.PhysicalRenewal.Mehl
