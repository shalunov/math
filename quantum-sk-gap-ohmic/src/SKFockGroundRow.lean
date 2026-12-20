module

public import SKFockForceMass
public import SKJointGroundRows

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [Fintype L] [DecidableEq L] {I : Type*}

theorem original_observed_weighted_entry_abs (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) (i₀ : I)
    (hmin : ∀ i, ell i₀ ≤ ell i) (r s : Option L) :
    Summable fun i => (ell i-ell i₀) * |fockEntry Ω hΩ b u r i₀ i * fockEntry Ω hΩ b u s i₀ i| := by
  have hE (i : I) : coupled Ω hΩ Γ g (u i) = ell i • (u i : Fock L) := (hu i).symm ▸ he i
  let R := rawObserved Ω r
  let v := powerTwoInDomain Ω hΩ (R (u i₀).1) (rawObserved_power Ω r
    (original_eigenvector_all_half_powers Ω hΩ Γ g (ell i₀) (u i₀) (hE i₀) 3))
  let V := coupled Ω hΩ Γ g v - ell i₀ • v.1
  let W := observed Ω hΩ s (u i₀)
  have hv : v.1 = observed Ω hΩ r (u i₀) :=
    lp.ext (funext (rawObserved_exact Ω hΩ r (u i₀)))
  have hV (i : I) : inner ℝ V (b i) =
      (ell i-ell i₀) * fockEntry Ω hΩ b u r i₀ i := by
    have hh := inner_comm_shift Ω hΩ Γ g (ell i₀) (ell i) v (u i) (hE i)
    rw [hu i, hv] at hh
    change inner ℝ V (b i) = (ell i-ell i₀) * inner ℝ (b i) (observed Ω hΩ r (u i₀))
    dsimp only [V]
    rw [hv]
    exact hh.trans (congrArg (fun t => (ell i-ell i₀)*t) (real_inner_comm _ _))
  have hs := summable_norm_iff.mpr (b.summable_inner_mul_inner V W)
  refine hs.congr ?_
  intro i
  rw [hV, Real.norm_eq_abs, mul_assoc, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (hmin i))]
  rfl

/-- Original-source oscillator row at a lowest-energy eigenvector. Includes exact
delta/zero double-commutator term and signed cross entries. No formal scalar
reciprocal or positivity assumption is used here. -/
theorem original_genuine_ground_force_row (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) (i₀ : I)
    (hmin : ∀ i, ell i₀ ≤ ell i) (r : Option L) (j : L) (z : ℂ) (hz : 0 < z.im) :
    let w : I → ℝ := fun i => ell i - ell i₀
    let a : Option L → I → ℝ := fun r i => fockEntry Ω hΩ b u r i₀ i
    let c : ℝ := -Real.sqrt (2 * Ω j) * g j
    (((Ω j)^2 : ℝ) + z) * SKJointKMS.groundCross w (a (some j)) (a r) z =
      (c : ℂ) * SKJointKMS.groundCross w (a none) (a r) z +
        (if r = some j then 1 else 0) := by
  dsimp only
  let w : I → ℝ := fun i => ell i - ell i₀
  let a : Option L → I → ℝ := fun r i => fockEntry Ω hΩ b u r i₀ i
  let c : ℝ := -Real.sqrt (2 * Ω j) * g j
  have hE (i : I) : coupled Ω hΩ Γ g (u i) = ell i • (u i : Fock L) := (hu i).symm ▸ he i
  have hmode (i : I) : ((Ω j)^2 - (w i)^2) * a (some j) i = c * a none i := by
    have h := actual_force_matrix_eom Ω hΩ Γ g (ell i₀) (ell i) (u i₀) (u i)
      (hE i₀) (hE i) j
    rw [hu i] at h
    change ((Ω j)^2 - (w i)^2) * inner ℝ (b i) (physicalQ Ω hΩ j (u i₀)) =
      c * inner ℝ (b i) (spinZ (u i₀ : Fock L))
    rw [real_inner_comm (physicalQ Ω hΩ j (u i₀)), real_inner_comm (spinZ (u i₀ : Fock L))]
    exact h
  have hmass : (∑' i, SKJointKMS.energyCrossMass (w i) (a (some j) i) (a r i)) =
      (if r = some j then (1 : ℂ) else 0) := by
    change (∑' i, ((2 * w i * a (some j) i * a r i : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_tsum]
    have h := (original_force_mass Ω hΩ Γ g b ell u hu he i₀ r j).2
    change (∑' i, 2 * w i * a (some j) i * a r i) = _ at h
    rw [h]
    split <;> norm_num
  rw [← hmass]
  exact SKJointKMS.groundCross_row w (a (some j)) (a none) (a r) (Ω j) c
    (fun i => sub_nonneg.mpr (hmin i))
    (original_observed_weighted_entry_abs Ω hΩ Γ g b ell u hu he i₀ hmin (some j) r)
    (original_observed_weighted_entry_abs Ω hΩ Γ g b ell u hu he i₀ hmin none r)
    hmode hz

end SKFock

#print axioms SKFock.original_observed_weighted_entry_abs
#print axioms SKFock.original_genuine_ground_force_row
