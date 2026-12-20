module

public import SKOriginalSpinSlices

@[expose] public section


noncomputable section
open scoped InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*}

private theorem original_inner_sum (u v : SKFock.Fock J) :
    ⟪u,v⟫_ℝ = ∑ s : Bool, ∑' q : J→ℕ, u (s,q)*v (s,q) := by
  have hs : Summable (fun p : SKFock.Index J => u p*v p) := by
    have h := lp.summable_inner (𝕜:=ℝ) u v
    simpa only [Real.inner_apply,mul_comm] using h
  calc
    _ = ∑' p : SKFock.Index J, u p*v p := by
      rw [lp.inner_eq_tsum]
      exact tsum_congr fun p => by rw [Real.inner_apply,mul_comm]
    _ = ∑' s : Bool, ∑' q : J→ℕ, u (s,q)*v (s,q) := hs.tsum_prod
    _ = _ := tsum_fintype _

/-- Orthogonal decomposition of the literal two original spin sections:
within a section the physical occupation inner product is unchanged. -/
theorem originalSpinPlace_inner (s r : Bool) (u v : FiniteBathFock J) :
    ⟪originalSpinPlace s u,originalSpinPlace r v⟫_ℝ =
      if s=r then ⟪u,v⟫_ℝ else 0 := by
  rw [original_inner_sum]
  simp only [Fintype.sum_bool,originalSpinPlace_at]
  cases s <;> cases r <;> simp [lp.inner_eq_tsum,mul_comm]

variable [Fintype J]

def originalCoherentSection (s : Bool) (z : J→ℝ) : SKFock.Fock J :=
  originalSpinPlace s (finiteFockCoherent z)

theorem originalCoherentSection_gram (s r : Bool) (z w : J→ℝ) :
    ⟪originalCoherentSection s z,originalCoherentSection r w⟫_ℝ =
      (if s=r then 1 else 0)*Real.exp (∑ j,z j*w j) := by
  unfold originalCoherentSection
  rw [originalSpinPlace_inner,finiteFock_gram]
  split <;> simp_all

theorem originalCoherentSection_total (u : SKFock.Fock J)
    (h : ∀ (s : Bool) (z : J→ℝ), ⟪u,originalCoherentSection s z⟫_ℝ=0) : u=0 := by
  have hv (s) : originalSpinSlice s u = 0 := by
    apply finiteFock_total
    intro z
    have hh := h s z
    rw [← originalSpinPlace_decomposition u,inner_add_left,originalCoherentSection,
      originalSpinPlace_inner,originalSpinPlace_inner] at hh
    cases s <;> simpa using hh
  rw [←originalSpinPlace_decomposition u,hv false,hv true]
  apply lp.ext
  funext q
  rw [lp.coeFn_add]
  change originalSpinPlace false 0 q + originalSpinPlace true 0 q = 0
  rcases q with ⟨s,q⟩
  cases s <;> simp [originalSpinPlace_at]

#print axioms originalSpinPlace_inner
#print axioms originalCoherentSection_total

end SK.PhysicalRenewal.Mehl
