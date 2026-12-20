module

public import SKFockForceMatrix
public import SKFockOriginalKMS

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def physicalVelocity (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L) :
    bathDomain Ω →ₗ[ℝ] Fock L :=
  ((Real.sqrt (2 * Ω j))⁻¹ * Ω j) • (createOn Ω hΩ j - destroyOn Ω hΩ j)

theorem velocity_exact (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (j : L) (u : bathDomain Ω) (q : Index L) :
    bracket (rawHamiltonian Ω Γ g) (rawPosition Ω j) u.1 q = physicalVelocity Ω hΩ j u q := by
  rw [rawH_bracket_position]
  change ((Real.sqrt (2 * Ω j))⁻¹ * Ω j) * (rawRaise j u.1 q - rawLower j u.1 q) = _
  rw [rawRaise_at, rawLower_at]
  rfl

theorem physicalVelocity_skew (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L) (u v : bathDomain Ω) :
    inner ℝ (physicalVelocity Ω hΩ j u) (v : Fock L) =
      -inner ℝ (u : Fock L) (physicalVelocity Ω hΩ j v) := by
  simp only [physicalVelocity, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, inner_sub_left, inner_sub_right]
  let hu := bathDomain_to_modeDomain Ω hΩ j u
  let hv := bathDomain_to_modeDomain Ω hΩ j v
  change ((Real.sqrt (2 * Ω j))⁻¹ * Ω j) *
      (inner ℝ (creator j u.1 hu) v.1 - inner ℝ (annihilator j u.1 hu) v.1) =
    -(((Real.sqrt (2 * Ω j))⁻¹ * Ω j) *
      (inner ℝ u.1 (creator j v.1 hv) - inner ℝ u.1 (annihilator j v.1 hv)))
  rw [creator_annihilator_adjoint_identity j u.1 v.1 hu hv]
  have h := (real_inner_comm _ _).trans
    ((creator_annihilator_adjoint_identity j v.1 u.1 hv hu).symm.trans (real_inner_comm _ _))
  rw [show inner ℝ (annihilator j u.1 hu) v.1 = inner ℝ u.1 (creator j v.1 hv) from h]
  ring

noncomputable def rawObserved (Ω : L → ℝ) (r : Option L) : RawOp L :=
  match r with | none => rawZ | some j => rawPosition Ω j

theorem rawObserved_exact (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (r : Option L)
    (u : bathDomain Ω) (q : Index L) : rawObserved Ω r u.1 q = observed Ω hΩ r u q := by
  cases r with
  | none => exact (spinZ_at u.1 q).symm
  | some j => exact rawPosition_exact Ω hΩ j u q

theorem rawObserved_power (Ω : L → ℝ) (r : Option L) {u : Raw L} {k : ℕ}
    (hu : PowerDomain (k+1) u) : PowerDomain k (rawObserved Ω r u) := by
  cases r with
  | none => exact powerDomain_sign (powerDomain_mono (Nat.le_succ k) hu)
  | some j => exact rawPosition_power Ω j hu

theorem actual_double_force_form (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (u : bathDomain Ω) (hu : PowerDomain 3 u.1) (r : Option L) (j : L) :
    2 * inner ℝ (physicalVelocity Ω hΩ j u) (observed Ω hΩ r u) =
      if r = some j then ‖u.1‖^2 else 0 := by
  let B := rawObserved Ω r
  let D := bracket (rawHamiltonian Ω Γ g) (rawPosition Ω j)
  let vB := powerTwoInDomain Ω hΩ (B u.1) (rawObserved_power Ω r hu)
  let vD := powerTwoInDomain Ω hΩ (D u.1) (rawVelocity_power Ω Γ g j hu)
  have hB : vB.1 = observed Ω hΩ r u := lp.ext (funext (rawObserved_exact Ω hΩ r u))
  have hD : vD.1 = physicalVelocity Ω hΩ j u := lp.ext (funext (velocity_exact Ω hΩ Γ g j u))
  have hBD : observed Ω hΩ r vD - physicalVelocity Ω hΩ j vB =
      if r = some j then u.1 else 0 := by
    apply lp.ext
    funext q
    change observed Ω hΩ r vD q - physicalVelocity Ω hΩ j vB q = _
    rw [← rawObserved_exact Ω hΩ r, ← velocity_exact Ω hΩ Γ g]
    change bracket B D u.1 q = _
    cases r with
    | none =>
      change bracket rawZ D u.1 q = _
      rw [show bracket rawZ D = 0 from raw_force_double_bracket_Z Ω Γ g j]
      rfl
    | some k =>
      change bracket (rawPosition Ω k) D u.1 q = _
      rw [show bracket (rawPosition Ω k) D = if k = j then 1 else 0 from
        raw_force_double_bracket_Q Ω hΩ Γ g k j]
      by_cases hs : k = j <;> simp [hs]
  have h := congrArg (fun w : Fock L => inner ℝ w u.1) hBD
  rw [inner_sub_left, observed_symmetric Ω hΩ r vD u, physicalVelocity_skew Ω hΩ j vB u,
    hD, hB] at h
  by_cases hr : r = some j
  · rw [if_pos hr, real_inner_self_eq_norm_sq] at h
    rw [if_pos hr]
    linarith [real_inner_comm (physicalVelocity Ω hΩ j u) (observed Ω hΩ r u)]
  · rw [if_neg hr, inner_zero_left] at h
    rw [if_neg hr]
    linarith [real_inner_comm (physicalVelocity Ω hΩ j u) (observed Ω hΩ r u)]

theorem velocity_matrix_entry (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (ell e : ℝ) (u v : bathDomain Ω) (hu : coupled Ω hΩ Γ g u = ell • u.1)
    (hv : coupled Ω hΩ Γ g v = e • v.1) (j : L) :
    inner ℝ (physicalVelocity Ω hΩ j u) v.1 = (e-ell) * inner ℝ (physicalQ Ω hΩ j u) v.1 := by
  let Q := rawPosition Ω j
  let w := powerTwoInDomain Ω hΩ (Q u.1)
    (rawPosition_power Ω j (original_eigenvector_all_half_powers Ω hΩ Γ g ell u hu 3))
  have hw : w.1 = physicalQ Ω hΩ j u := lp.ext (funext (rawPosition_exact Ω hΩ j u))
  have hV : physicalVelocity Ω hΩ j u = coupled Ω hΩ Γ g w - ell • w.1 := by
    apply lp.ext
    have h := comm_against_eigen Ω hΩ Γ g ell u w hu Q rfl
    exact (funext (velocity_exact Ω hΩ Γ g j u)).symm.trans h
  rw [hV, inner_comm_shift Ω hΩ Γ g ell e w v hv, hw]

/-- The exact spin/force double-commutator mass as a summable original-basis
identity. Holds for any reference eigenvector, hence also for the actual ground
index. Degenerate eigenvalues contribute zero without any omission. -/
theorem original_force_mass {I : Type*} (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) (i₀ : I) (r : Option L) (j : L) :
    let a := fockEntry Ω hΩ b u
    let m : I → ℝ := fun i => 2 * (ell i - ell i₀) * a (some j) i₀ i * a r i₀ i
    Summable m ∧ (∑' i, m i) = if r = some j then 1 else 0 := by
  let V := physicalVelocity Ω hΩ j (u i₀)
  let W := observed Ω hΩ r (u i₀)
  have hE (i : I) : coupled Ω hΩ Γ g (u i) = ell i • (u i : Fock L) := (hu i).symm ▸ he i
  have hV (i : I) : inner ℝ V (b i) =
      (ell i-ell i₀) * fockEntry Ω hΩ b u (some j) i₀ i := by
    have h := velocity_matrix_entry Ω hΩ Γ g (ell i₀) (ell i) (u i₀) (u i)
      (hE i₀) (hE i) j
    rw [hu i] at h
    change inner ℝ V (b i) = (ell i-ell i₀) * inner ℝ (b i) (physicalQ Ω hΩ j (u i₀))
    exact h.trans (congrArg (fun t => (ell i-ell i₀) * t) (real_inner_comm _ _))
  have hs := (b.summable_inner_mul_inner V W).mul_left 2
  have hsum := b.tsum_inner_mul_inner V W
  have hW (i : I) : inner ℝ (b i) W = fockEntry Ω hΩ b u r i₀ i := rfl
  simp_rw [hV, hW] at hs hsum
  have hh := actual_double_force_form Ω hΩ Γ g (u i₀)
    (original_eigenvector_all_half_powers Ω hΩ Γ g (ell i₀) (u i₀) (hE i₀) 3) r j
  rw [hu i₀, b.orthonormal.1 i₀, one_pow] at hh
  dsimp only
  constructor
  · exact hs.congr fun _ => by ring
  · rw [← hh, ← hsum, ← tsum_mul_left]
    exact tsum_congr fun _ => by ring

end SKFock

#print axioms SKFock.physicalVelocity_skew
#print axioms SKFock.actual_double_force_form
#print axioms SKFock.original_force_mass
