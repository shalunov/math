module

public import SKFockMoments
public import SKJointKMSMixed

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [Fintype L] [DecidableEq L] {I : Type*}

noncomputable def observed (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (r : Option L)
    (u : bathDomain Ω) : Fock L :=
  match r with
  | none => spinZ (u : Fock L)
  | some j => physicalQ Ω hΩ j u

theorem observed_symmetric (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (r : Option L)
    (u v : bathDomain Ω) :
    inner ℝ (observed Ω hΩ r u) (v : Fock L) =
      inner ℝ (u : Fock L) (observed Ω hΩ r v) := by
  cases r with
  | none => exact spinZ_symmetric _ _
  | some j => exact physicalQ_symmetric Ω hΩ j u v

noncomputable def fockEntry (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (b : HilbertBasis I ℝ (Fock L))
    (u : I → bathDomain Ω) (r : Option L) (i j : I) : ℝ :=
  inner ℝ (b j) (observed Ω hΩ r (u i))

theorem fockEntry_symm (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (b : HilbertBasis I ℝ (Fock L))
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i) (r : Option L) (i j : I) :
    fockEntry Ω hΩ b u r i j = fockEntry Ω hΩ b u r j i := by
  rw [fockEntry, fockEntry, ← hu i, ← hu j]
  exact (observed_symmetric Ω hΩ r (u j) (u i)).symm.trans (real_inner_comm _ _)

theorem fockEntry_l2 (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (b : HilbertBasis I ℝ (Fock L))
    (u : I → bathDomain Ω) (r : Option L) (i : I) :
    Summable (fun j => (fockEntry Ω hΩ b u r i j)^2) ∧
      (∑' j, (fockEntry Ω hΩ b u r i j)^2) = ‖observed Ω hΩ r (u i)‖^2 := by
  let v := observed Ω hΩ r (u i)
  have hr (j : I) : b.repr v j = fockEntry Ω hΩ b u r i j := b.repr_apply_apply v j
  have hm := (square_summable_iff (b.repr v)).2 (lp.memℓp (b.repr v))
  have hn : ‖b.repr v‖^2 = ∑' j, (b.repr v j)^2 := by
    simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast,
      Real.norm_eq_abs, sq_abs] using
      lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) (b.repr v)
  rw [LinearIsometryEquiv.norm_map] at hn
  simp_rw [hr] at hm hn
  exact ⟨hm, hn.symm⟩

theorem fockEntry_observed_moment (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ) (u : I → bathDomain Ω)
    (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) (β : ℝ) (hβ : 0 < β) (r : Option L) :
    Summable fun i => Real.exp (-β * ell i) * ‖observed Ω hΩ r (u i)‖^2 := by
  cases r with
  | some j => exact original_thermal_position_moment Ω hΩ Γ g b ell u hu he β hβ j
  | none =>
    have hs := original_gibbs_summable Ω hΩ Γ g b ell (fun i => ⟨u i, hu i, he i⟩) β hβ
    apply hs.of_nonneg_of_le (fun _ => by positivity)
    intro i
    apply mul_le_of_le_one_right (Real.exp_nonneg _)
    have h := spinZ_norm_le (u i : Fock L)
    rw [hu i, b.orthonormal.1 i] at h
    change ‖spinZ (u i : Fock L)‖^2 ≤ 1
    rw [hu i]
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)).2 h

theorem exact_fock_entry_edge_moment (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ) (u : I → bathDomain Ω)
    (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) (β : ℝ) (hβ : 0 < β) (r : Option L) :
    Summable fun p : I × I =>
      SKJointKMS.edge β (ell p.1) (ell p.2) * (fockEntry Ω hΩ b u r p.1 p.2)^2 := by
  let a := fockEntry Ω hΩ b u r
  let w : I → ℝ := fun i => Real.exp (-β * ell i)
  have h₁ : Summable (fun p : I × I => w p.1 * (a p.1 p.2)^2) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))).2
    constructor
    · intro i
      exact ((fockEntry_l2 Ω hΩ b u r i).1).mul_left (w i)
    · have hh : (fun i => ∑' j, w i * (a i j)^2) =
          (fun i => w i * ‖observed Ω hΩ r (u i)‖^2) := by
        funext i
        rw [tsum_mul_left]
        exact congrArg (fun x => w i * x) (fockEntry_l2 Ω hΩ b u r i).2
      rw [hh]
      exact fockEntry_observed_moment Ω hΩ Γ g b ell u hu he β hβ r
  have h₂ : Summable (fun p : I × I => w p.2 * (a p.1 p.2)^2) :=
    (h₁.comp_injective (Equiv.prodComm I I).injective).congr (fun p => by
      change w p.2 * (a p.2 p.1)^2 = _
      exact congrArg (fun x => w p.2 * x^2) (fockEntry_symm Ω hΩ b u hu r p.2 p.1))
  exact ((h₁.add h₂).div_const 2).congr (fun p => by
    unfold SKJointKMS.edge
    change _ = ((w p.1 + w p.2) / 2) * (a p.1 p.2)^2
    ring)

noncomputable def fockPartition (β : ℝ) (ell : I → ℝ) : ℝ := ∑' i, Real.exp (-β * ell i)

theorem fockPartition_pos (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i)
    (β : ℝ) (hβ : 0 < β) : 0 < fockPartition β ell := by
  classical
  have hI : Nonempty I := by
    by_contra hn
    have := not_nonempty_iff.mp hn
    have h := (occupation_mode_parseval b (false, fun _ => 0)).2
    simp at h
  let i : I := Classical.choice hI
  have hs := original_gibbs_summable Ω hΩ Γ g b ell (fun i => ⟨u i, hu i, he i⟩) β hβ
  exact (Real.exp_pos (-β * ell i)).trans_le (hs.le_tsum i (fun _ _ => Real.exp_nonneg _))

/-- Exact signed cross law on the original coupled energy basis, with actual finite
Gibbs normalization and square-summable force matrix coefficients. This is the
energy-sum representation, not an identification with a path/Mehler trace. -/
theorem original_fock_signed_kms [Countable I] (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i)
    (β t : ℝ) (hβ : 0 < β) (ht : 0 ≤ t) (hbt : t ≤ β) (r s : Option L) :
    SKJointKMS.signedTest (SKJointKMS.mixedMass β (fockPartition β ell) ell
      (fockEntry Ω hΩ b u) r s) (SKJointKMS.frequency ell) (SKJointKMS.fold β t) =
      (∑' p, SKJointKMS.raw β t ell (SKJointKMS.mixedGram (fockEntry Ω hΩ b u) r s) p) /
        fockPartition β ell :=
  SKJointKMS.mixed_kms ht hbt (fockPartition_pos Ω hΩ Γ g b ell u hu he β hβ) ell
    (fockEntry Ω hΩ b u) r s (fockEntry_symm Ω hΩ b u hu)
    (exact_fock_entry_edge_moment Ω hΩ Γ g b ell u hu he β hβ)

/-- Positive tested Gram law for the original coupled energy frame. -/
theorem original_fock_positive_gram_kms [Countable I] (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i)
    (β t : ℝ) (hβ : 0 < β) (ht : 0 ≤ t) (hbt : t ≤ β) (a : Option L → ℝ) :
    (∫ x, SKJointKMS.fold β t x ∂SKJointKMS.gramLaw β (fockPartition β ell) ell
      (fockEntry Ω hΩ b u) a) =
      (∑' p, SKJointKMS.raw β t ell (SKJointKMS.squareGram (fockEntry Ω hΩ b u) a) p) /
        fockPartition β ell :=
  SKJointKMS.gramLaw_kms ht hbt (fockPartition_pos Ω hΩ Γ g b ell u hu he β hβ) ell
    (fockEntry Ω hΩ b u) a (fockEntry_symm Ω hΩ b u hu)
    (exact_fock_entry_edge_moment Ω hΩ Γ g b ell u hu he β hβ)

end SKFock

#print axioms SKFock.fockEntry_symm
#print axioms SKFock.exact_fock_entry_edge_moment
#print axioms SKFock.fockPartition_pos
#print axioms SKFock.original_fock_signed_kms
#print axioms SKFock.original_fock_positive_gram_kms
