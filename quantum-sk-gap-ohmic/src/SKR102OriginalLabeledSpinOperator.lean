module

public import SKClock
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section


noncomputable section

open scoped BigOperators ENNReal InnerProductSpace lp Classical
open Micro

namespace SK.PhysicalRenewal.Mehl

/-- Literal spin cube times occupation counts of the common unshifted
oscillator basis. The label set of the oscillators need not be finite for
the spin operator; finiteness only enters the separate heat traces. -/
abbrev R102SpinOccupation (n : ℕ) (J : Type*) := Cube n × (J → ℕ)

/-- Whole, untruncated real spin/oscillator space used in the original
heat construction. -/
abbrev R102SpinBath (n : ℕ) (J : Type*) := lp (fun _ : R102SpinOccupation n J => ℝ) 2

variable {n : ℕ} {J : Type*}

theorem r102_micro_flip_involutive (i : Fin n) : Function.Involutive (Micro.flip i) := by
  intro x
  funext j
  by_cases h : j=i <;> simp [Micro.flip,h]

/-- The exact original tape flip on the spin index and identity on the
occupation index; this is not a permutation of any rotated basis. -/
def r102LabeledSpinIndexFlip (i : Fin n) : R102SpinOccupation n J ≃ R102SpinOccupation n J where
  toFun q := (Micro.flip i q.1,q.2)
  invFun q := (Micro.flip i q.1,q.2)
  left_inv q := Prod.ext (r102_micro_flip_involutive i q.1) rfl
  right_inv q := Prod.ext (r102_micro_flip_involutive i q.1) rfl

@[simp] theorem r102_labeled_spin_index_flip_apply (i : Fin n) (q : R102SpinOccupation n J) :
    r102LabeledSpinIndexFlip i q=(Micro.flip i q.1,q.2) := rfl

@[simp] theorem r102_labeled_spin_index_flip_twice (i : Fin n) (q : R102SpinOccupation n J) :
    r102LabeledSpinIndexFlip i (r102LabeledSpinIndexFlip i q)=q :=
  (r102LabeledSpinIndexFlip i).left_inv q

def r102SpinFlipVector (i : Fin n) (u : R102SpinBath n J) : R102SpinBath n J :=
  ⟨fun q => u (r102LabeledSpinIndexFlip i q),memℓp_gen <|
    ((memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp (lp.memℓp u)).comp_injective
      (r102LabeledSpinIndexFlip i).injective⟩

theorem r102_spin_flip_vector_norm (i : Fin n) (u : R102SpinBath n J) :
    ‖r102SpinFlipVector i u‖=‖u‖ := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  have hs : ‖r102SpinFlipVector i u‖ ^ (2:ℝ≥0∞).toReal=‖u‖ ^ (2:ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp,lp.norm_rpow_eq_tsum hp]
    exact (r102LabeledSpinIndexFlip i).tsum_eq (fun p => ‖u p‖^(2:ℝ≥0∞).toReal)
  exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp hs

/-- Exact labeled spin flip as a surjective linear isometry, on the
full occupation Hilbert space. Its inverse is the same site flip. -/
def r102LabeledSpinFlipEquiv (i : Fin n) : R102SpinBath n J ≃ₗᵢ[ℝ] R102SpinBath n J where
  toFun := r102SpinFlipVector i
  invFun := r102SpinFlipVector i
  left_inv u := lp.ext (funext fun q => congrArg u (r102_labeled_spin_index_flip_twice i q))
  right_inv u := lp.ext (funext fun q => congrArg u (r102_labeled_spin_index_flip_twice i q))
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)
  norm_map' := r102_spin_flip_vector_norm i

/-- Literal bounded X_i to use in the Dyson insertion list. -/
def r102LabeledSpinFlip (i : Fin n) : R102SpinBath n J →L[ℝ] R102SpinBath n J :=
  (r102LabeledSpinFlipEquiv (J:=J) i).toLinearIsometry.toContinuousLinearMap

theorem r102_labeled_spin_flip_at (i : Fin n) (u : R102SpinBath n J) (q : R102SpinOccupation n J) :
    r102LabeledSpinFlip i u q=u (r102LabeledSpinIndexFlip i q) := rfl

theorem r102_labeled_spin_flip_involutive (i : Fin n) :
    Function.Involutive (r102LabeledSpinFlip (J:=J) i) :=
  (r102LabeledSpinFlipEquiv i).left_inv

theorem r102_labeled_spin_flip_unitary (i : Fin n) :
    r102LabeledSpinFlip (J:=J) i ∈ unitary (R102SpinBath n J →L[ℝ] R102SpinBath n J) := by
  let u : unitary (R102SpinBath n J →L[ℝ] R102SpinBath n J) :=
    Unitary.linearIsometryEquiv.symm (r102LabeledSpinFlipEquiv (J:=J) i)
  exact u.property

theorem r102_labeled_spin_flip_symmetric (i : Fin n) :
    ((r102LabeledSpinFlip (J:=J) i).toLinearMap).IsSymmetric := by
  intro u v
  change inner ℝ (r102LabeledSpinFlip i u) v = inner ℝ u (r102LabeledSpinFlip i v)
  simp only [lp.inner_eq_tsum,r102_labeled_spin_flip_at]
  calc
    _ = ∑' q,inner ℝ (u (r102LabeledSpinIndexFlip i (r102LabeledSpinIndexFlip i q)))
        (v (r102LabeledSpinIndexFlip i q)) :=
      ((r102LabeledSpinIndexFlip i).tsum_eq
        (fun q => inner ℝ (u (r102LabeledSpinIndexFlip i q)) (v q))).symm
    _ = _ := by simp only [r102_labeled_spin_index_flip_twice]

theorem r102_labeled_spin_flip_selfAdjoint (i : Fin n) :
    IsSelfAdjoint (r102LabeledSpinFlip (J:=J) i) :=
  (r102_labeled_spin_flip_symmetric i).isSelfAdjoint

theorem r102_labeled_spin_flip_norm_le (i : Fin n) :
    ‖r102LabeledSpinFlip (J:=J) i‖≤1 :=
  (r102LabeledSpinFlip i).opNorm_le_bound zero_le_one (fun u => by
    rw [one_mul];exact ((r102LabeledSpinFlipEquiv i).norm_map u).le)

/-- The unshifted common delta Hilbert basis, distinct from either
slab’s displaced spectral basis. -/
def r102CommonSpinOccupationBasis : HilbertBasis (R102SpinOccupation n J) ℝ (R102SpinBath n J) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (R102SpinBath n J))

theorem r102_common_spin_occupation_basis_at (q : R102SpinOccupation n J) :
    r102CommonSpinOccupationBasis q=lp.single 2 q 1 := by
  classical
  exact ((r102CommonSpinOccupationBasis (n:=n) (J:=J)).repr_symm_single q).symm

theorem r102_labeled_spin_flip_basis (i : Fin n) (q : R102SpinOccupation n J) :
    r102LabeledSpinFlip i (r102CommonSpinOccupationBasis q)=
      r102CommonSpinOccupationBasis (r102LabeledSpinIndexFlip i q) := by
  classical
  simp only [r102_common_spin_occupation_basis_at]
  apply lp.ext
  funext p
  rw [r102_labeled_spin_flip_at]
  have e : r102LabeledSpinIndexFlip i p=q ↔ p=r102LabeledSpinIndexFlip i q := by
    constructor
    · intro h
      rw [← h,r102_labeled_spin_index_flip_twice]
    · intro h
      rw [h,r102_labeled_spin_index_flip_twice]
  simp only [lp.single_apply]
  by_cases hp : p=r102LabeledSpinIndexFlip i q
  · rw [e.mpr hp,Pi.single_eq_same,hp,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (e.not.mpr hp),Pi.single_eq_of_ne hp]

/-- Matrix convention is row p (output) and column q (input).
The occupation label is unchanged exactly, not only in norm. -/
theorem r102_labeled_spin_flip_matrix (i : Fin n) (p q : R102SpinOccupation n J) :
    inner ℝ (r102CommonSpinOccupationBasis p) (r102LabeledSpinFlip i (r102CommonSpinOccupationBasis q))
      = if p.1=Micro.flip i q.1 ∧ p.2=q.2 then 1 else 0 := by
  classical
  rw [r102_labeled_spin_flip_basis]
  simp only [r102_common_spin_occupation_basis_at,lp.inner_single_left,Real.inner_apply,one_mul,
    lp.single_apply,r102_labeled_spin_index_flip_apply]
  by_cases h : p=(Micro.flip i q.1,q.2)
  · rw [if_pos (Prod.ext_iff.mp h),h,Pi.single_eq_same]
  · rw [if_neg (fun e => h (Prod.ext e.1 e.2)),Pi.single_eq_of_ne h]

/-- The positive insertion operator B = Γ∑ᵢXᵢ; the original
Hamiltonian contains -B. -/
def r102OriginalTransverseInsertion (Γ : ℝ) : R102SpinBath n J →L[ℝ] R102SpinBath n J :=
  Γ • ∑ i : Fin n,r102LabeledSpinFlip i

theorem r102_original_transverse_insertion_selfAdjoint (Γ : ℝ) :
    IsSelfAdjoint (r102OriginalTransverseInsertion (n:=n) (J:=J) Γ) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro u v
  simp only [r102OriginalTransverseInsertion,ContinuousLinearMap.coe_coe,
    smul_apply,sum_apply,inner_smul_left,inner_smul_right,
    RCLike.conj_to_real,inner_sum,sum_inner]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => r102_labeled_spin_flip_symmetric i u v)

theorem r102_original_transverse_insertion_norm (Γ : ℝ) :
    ‖r102OriginalTransverseInsertion (n:=n) (J:=J) Γ‖≤(n:ℝ)*|Γ| := by
  rw [r102OriginalTransverseInsertion,norm_smul,Real.norm_eq_abs,mul_comm (n:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    ‖∑ i : Fin n,r102LabeledSpinFlip (J:=J) i‖ ≤ ∑ i : Fin n,‖r102LabeledSpinFlip (J:=J) i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin n,(1:ℝ) := Finset.sum_le_sum fun i _ => r102_labeled_spin_flip_norm_le i
    _ = n := by simp

theorem r102_original_transverse_insertion_norm_nonneg {Γ : ℝ} (hΓ : 0≤Γ) :
    ‖r102OriginalTransverseInsertion (n:=n) (J:=J) Γ‖≤(n:ℝ)*Γ := by
  simpa only [abs_of_nonneg hΓ] using (r102_original_transverse_insertion_norm (n:=n) (J:=J) Γ)

theorem r102_original_transverse_insertion_matrix (Γ : ℝ) (p q : R102SpinOccupation n J) :
    inner ℝ (r102CommonSpinOccupationBasis p)
      (r102OriginalTransverseInsertion Γ (r102CommonSpinOccupationBasis q)) =
        Γ * ∑ i : Fin n,(if p.1=Micro.flip i q.1 ∧ p.2=q.2 then (1:ℝ) else 0) := by
  classical
  simp only [r102OriginalTransverseInsertion,smul_apply,sum_apply,
    inner_smul_right,inner_sum,r102_labeled_spin_flip_matrix]

#print axioms r102_labeled_spin_flip_unitary
#print axioms r102_labeled_spin_flip_involutive
#print axioms r102_labeled_spin_flip_selfAdjoint
#print axioms r102_labeled_spin_flip_norm_le
#print axioms r102_labeled_spin_flip_matrix
#print axioms r102_original_transverse_insertion_selfAdjoint
#print axioms r102_original_transverse_insertion_norm_nonneg
#print axioms r102_original_transverse_insertion_matrix

end SK.PhysicalRenewal.Mehl
