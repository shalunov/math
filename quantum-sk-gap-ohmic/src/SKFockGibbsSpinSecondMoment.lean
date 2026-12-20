module

public import SKFockGibbsSpinNormalization

@[expose] public section

namespace SKFock

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- Exact second-frequency moment on every **original** coupled eigenvector.
The operator commutator is -2Γ XZ, so the bound is independent of all
retained forced bath modes and their individual truncation frequencies. -/
theorem original_spin_transition_second_moment (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) :
    let a (j : I) := fockEntry Ω hΩ b u none i j
    let m (j : I) := ((E j-E i)*a j)^2
    Summable m ∧ (∑' j, m j)=4*Γ^2 := by
  dsimp only
  let a (j : I) := fockEntry Ω hΩ b u none i j
  have hE (j : I) : coupled Ω hΩ Γ g (u j) = E j • (u j : Fock L) :=
    (hu j).symm ▸ he j
  have hp := original_eigenvector_all_half_powers Ω hΩ Γ g (E i) (u i) (hE i) 3
  let v := powerTwoInDomain Ω hΩ (rawZ (u i).1) (rawObserved_power Ω none hp)
  have hv : v.1 = spinZ (u i : Fock L) :=
    lp.ext (funext (rawObserved_exact Ω hΩ none (u i)))
  let V := (-2*Γ) • spinXLinear (spinZ (u i : Fock L))
  have hV : V = coupled Ω hΩ Γ g v - E i • v.1 := by
    have hh := comm_against_eigen Ω hΩ Γ g (E i) (u i) v (hE i) rawZ rfl
    rw [rawH_spin_bracket] at hh
    exact lp.ext hh
  have hcoef (j : I) : ⟪V,b j⟫_ℝ=(E j-E i)*a j := by
    rw [hV]
    have h := inner_comm_shift Ω hΩ Γ g (E i) (E j) v (u j) (hE j)
    rw [hu j] at h
    calc
      _ = (E j-E i)*⟪(v : Fock L),b j⟫_ℝ := h
      _ = _ := by rw [hv,real_inner_comm]; rfl
  have hterm (j : I) : ⟪V,b j⟫_ℝ*⟪b j,V⟫_ℝ=((E j-E i)*a j)^2 := by
    rw [real_inner_comm V (b j), hcoef, pow_two]
  have hs := b.summable_inner_mul_inner V V
  have hs' := b.tsum_inner_mul_inner V V
  simp_rw [hterm] at hs hs'
  refine ⟨hs,hs'.trans ?_⟩
  have hz : ‖spinZ (u i : Fock L)‖^2=1 := by
    calc
      _ = ‖(u i : Fock L)‖^2 := by
        simp only [norm_sq_occupation,spinZ_at,mul_pow,spinSign_sq,one_mul]
      _ = _ := by rw [hu i,b.orthonormal.1 i,one_pow]
  rw [real_inner_self_eq_norm_sq]
  change ‖(-2*Γ) • spinFlipVector (spinZ (u i : Fock L))‖^2=_
  have hn : |(-2*Γ : ℝ)|^2=4*Γ^2 := by rw [sq_abs]; ring
  rw [norm_smul,Real.norm_eq_abs,mul_pow,spinFlipVector_norm,hz,mul_one,hn]

/-- Genuine full ground Gibbs spin measure has exact Ward second moment,
including when the ground projection has multiplicity. Degenerate transitions
at zero are retained, and contribute zero to this moment. -/
theorem original_fock_groundMixture_spin_second_moment (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) :
    (∫⁻ w, ENNReal.ofReal (w^2) ∂actualGroundSpinMeasure E i₀
      (fockEntry Ω hΩ b u none)) = ENNReal.ofReal (4*Γ^2) := by
  classical
  let a := fockEntry Ω hΩ b u none
  let m (p : FullGroundTransitions E i₀) := ((E p.2-E i₀)*a p.1 p.2)^2
  let S := (mixtureScale E i₀)^2
  have hG := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hG' : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hG
  have := groundLabels_finite E i₀ hG'
  let := Fintype.ofFinite (GroundLabels E i₀)
  have hrow (i : GroundLabels E i₀) : Summable (fun j => m (i,j)) ∧
      (∑' j, m (i,j))=4*Γ^2 := by
    simpa only [m,← i.property] using original_spin_transition_second_moment Ω hΩ Γ g b E u hu he i.1
  have hsum : Summable m := (summable_prod_of_nonneg (fun p => sq_nonneg _)).mpr
    ⟨fun i => (hrow i).1,summable_of_hasFiniteSupport (Set.toFinite _)⟩
  have hMul (p : FullGroundTransitions E i₀) :
      ENNReal.ofReal (actualGroundSpinWeight E i₀ a p) * ENNReal.ofReal ((E p.2-E i₀)^2) =
      ENNReal.ofReal (S*m p) := by
    rw [← ENNReal.ofReal_mul (show 0≤actualGroundSpinWeight E i₀ a p from sq_nonneg _)]
    congr 1
    dsimp [actualGroundSpinWeight,S,m]
    ring
  have hIntegral : (∫⁻ w, ENNReal.ofReal (w^2) ∂actualGroundSpinMeasure E i₀ a) =
      ∑' p : FullGroundTransitions E i₀, ENNReal.ofReal (S*m p) := by
    unfold actualGroundSpinMeasure SKJointKMS.atoms
    rw [lintegral_sum_measure]
    apply tsum_congr
    intro p
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    exact hMul p
  change (∫⁻ w, ENNReal.ofReal (w^2) ∂actualGroundSpinMeasure E i₀ a) = _
  rw [hIntegral, ← ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hsum.mul_left S), tsum_mul_left, hsum.tsum_prod]
  simp_rw [fun i => (hrow i).2]
  have hlen : (∑' _ : GroundLabels E i₀, (4*Γ^2))=groundMultiplicity E i₀*(4*Γ^2) := by
    rw [groundMultiplicity,tsum_fintype,Nat.card_eq_fintype_card]
    simp
  rw [hlen,mixtureScale_sq,←mul_assoc,
    inv_mul_cancel₀ (groundMultiplicity_pos E i₀).ne',one_mul]

end SKFock

#print axioms SKFock.original_spin_transition_second_moment
#print axioms SKFock.original_fock_groundMixture_spin_second_moment
