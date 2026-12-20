module

public import SKFockThirdWardRows

@[expose] public section

namespace SKFock

open scoped InnerProductSpace BigOperators

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- Exact third Ward f-sum for the original eigenframe, before replacing
the literal spin–bath force expectation by its line integral. -/
theorem original_spin_transition_third_moment (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) :
    let a (j : I) := fockEntry Ω hΩ b u none i j
    let m (j : I) := (E j-E i)^3*(a j)^2
    Summable m ∧ (∑' j, m j)=4*Γ^2*
      (2*Γ*⟪spinXLinear (b i),b i⟫_ℝ -
        2*⟪spinZ (u i : Fock L),wardBathField Ω hΩ g (u i)⟫_ℝ) := by
  dsimp only
  let x : Fock L := u i
  let Z := spinZ x
  let W := spinXLinear Z
  let B := wardBathField Ω hΩ g (u i)
  let a (j : I) := fockEntry Ω hΩ b u none i j
  let Δ (j : I) := E j-E i
  have hE (j : I) : coupled Ω hΩ Γ g (u j) = E j • (u j : Fock L) :=
    (hu j).symm ▸ he j
  have hp := original_eigenvector_all_half_powers Ω hΩ Γ g (E i) (u i) (hE i) 3
  let v := powerTwoInDomain Ω hΩ (rawZ (u i).1) (rawObserved_power Ω none hp)
  let r := powerTwoInDomain Ω hΩ (rawWardR (u i).1)
    (rawWardR_power (powerDomain_mono (by decide : 2≤3) hp))
  have hv : v.1 = Z := lp.ext (funext (rawObserved_exact Ω hΩ none (u i)))
  have hr : r.1 = W := lp.ext (funext (rawWardR_apply (u i).1))
  have hZ : coupled Ω hΩ Γ g v - E i • v.1 = (-2*Γ) • W := by
    have h := comm_against_eigen Ω hΩ Γ g (E i) (u i) v (hE i) rawZ rfl
    rw [rawH_spin_bracket] at h
    exact lp.ext h.symm
  have hW : coupled Ω hΩ Γ g r - E i • r.1 = (-2*Γ) • Z + (-2:ℝ) • spinXLinear B := by
    have h := comm_against_eigen Ω hΩ Γ g (E i) (u i) r (hE i) rawWardR rfl
    rw [rawH_bracket_rawWardR] at h
    apply lp.ext
    funext q
    have hh := congrFun h.symm q
    change (coupled Ω hΩ Γ g r - E i • r.1 : Fock L) q =
      (-2*Γ)*Z q+(-2)*B (flipEquiv q)
    exact hh.trans (by
      change (-2*Γ)*Z q+(-2)*rawWardB g (u i).1 (flipEquiv q) = _
      rw [rawWardB_exact Ω hΩ])
  let Y := coupled Ω hΩ Γ g r - E i • r.1
  have hFactor (j : I) : (-2*Γ)*⟪W,b j⟫_ℝ = Δ j*a j := by
    have h := inner_comm_shift Ω hΩ Γ g (E i) (E j) v (u j) (hE j)
    rw [hu j,hZ,inner_smul_left,RCLike.conj_to_real,hv,real_inner_comm (b j) Z] at h
    exact h
  have hY (j : I) : ⟪Y,b j⟫_ℝ = Δ j*⟪W,b j⟫_ℝ := by
    have h := inner_comm_shift Ω hΩ Γ g (E i) (E j) r (u j) (hE j)
    rw [hu j,hr] at h
    exact h
  have hterm (j : I) : Δ j^3*(a j)^2 = 4*Γ^2*(⟪Y,b j⟫_ℝ*⟪b j,W⟫_ℝ) := by
    rw [hY,real_inner_comm W (b j)]
    calc
      _ = Δ j * (Δ j*a j)^2 := by ring
      _ = _ := by rw [← hFactor]; ring
  have hS := b.summable_inner_mul_inner Y W
  have hT := b.tsum_inner_mul_inner Y W
  change Summable (fun j => Δ j^3*(a j)^2) ∧
      (∑' j, Δ j^3*(a j)^2)=4*Γ^2*(2*Γ*⟪spinXLinear (b i),b i⟫_ℝ-2*⟪Z,B⟫_ℝ)
  simp_rw [hterm]
  refine ⟨hS.mul_left _,?_⟩
  rw [tsum_mul_left,hT]
  congr 1
  change ⟪(coupled Ω hΩ Γ g r - E i • r.1 : Fock L),W⟫_ℝ=_
  rw [hW,inner_add_left,inner_smul_left,inner_smul_left,
    RCLike.conj_to_real,RCLike.conj_to_real,real_inner_comm W Z]
  change (-2*Γ)*⟪spinXLinear (spinZ x),spinZ x⟫_ℝ+
    (-2)*⟪spinXLinear B,spinXLinear Z⟫_ℝ=_
  rw [flip_z_inner_flip,spinX_inner_both,real_inner_comm Z B]
  have hx : x=b i := hu i
  rw [← hx]
  ring

theorem original_ground_spin_third_cap (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) (hm : ∀ j, E i≤E j) :
    let a (j : I) := fockEntry Ω hΩ b u none i j
    let m (j : I) := (E j-E i)^3*(a j)^2
    Summable m ∧ (∑' j, m j)≤4*Γ^2*(2*|Γ|+4*∑ l, (g l)^2/Ω l) := by
  have ⟨hS,hE⟩ := original_spin_transition_third_moment Ω hΩ Γ g b E u hu he i
  have hM := (original_spin_first_moment Ω hΩ Γ g b E u hu he i).2
  dsimp only at hM
  have hx := hM.1.symm.le.trans hM.2
  have hB := original_ground_ZB_abs_cap Ω hΩ Γ g b E u hu he i hm
  refine ⟨hS,?_⟩
  rw [hE]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [neg_le_abs ⟪spinZ (u i : Fock L),wardBathField Ω hΩ g (u i)⟫_ℝ]

end SKFock

#print axioms SKFock.original_spin_transition_third_moment
#print axioms SKFock.original_ground_spin_third_cap
