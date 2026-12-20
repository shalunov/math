module

public import SKFockWardFieldQuadratic

@[expose] public section

namespace SKFock

open scoped InnerProductSpace BigOperators

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- Uniform fourth moment on the original physical ground spin row.
This bound only uses the actual positive-frequency oscillator pull-through
and aggregate CCR. It makes no claim about a fifth moment. -/
theorem original_ground_spin_fourth_cap (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) (hm : ∀ j, E i≤E j) :
    let a (j : I) := fockEntry Ω hΩ b u none i j
    let m (j : I) := (E j-E i)^4*(a j)^2
    Summable m ∧ (∑' j, m j)≤32*Γ^2*
      (Γ^2+4*(∑ l,(g l)^2/Ω l)^2+2*(∑ l,(g l)^2)) := by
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
  let Y := coupled Ω hΩ Γ g r - E i • r.1
  have hW : Y = (-2*Γ) • Z + (-2:ℝ) • spinXLinear B := by
    have h := comm_against_eigen Ω hΩ Γ g (E i) (u i) r (hE i) rawWardR rfl
    rw [rawH_bracket_rawWardR] at h
    apply lp.ext
    funext q
    have hh := congrFun h.symm q
    change Y q = (-2*Γ)*Z q+(-2)*B (flipEquiv q)
    exact hh.trans (by
      change (-2*Γ)*Z q+(-2)*rawWardB g (u i).1 (flipEquiv q) = _
      rw [rawWardB_exact Ω hΩ])
  have hFactor (j : I) : (-2*Γ)*⟪W,b j⟫_ℝ = Δ j*a j := by
    have h := inner_comm_shift Ω hΩ Γ g (E i) (E j) v (u j) (hE j)
    rw [hu j,hZ,inner_smul_left,RCLike.conj_to_real,hv,real_inner_comm (b j) Z] at h
    exact h
  have hY (j : I) : ⟪Y,b j⟫_ℝ = Δ j*⟪W,b j⟫_ℝ := by
    have h := inner_comm_shift Ω hΩ Γ g (E i) (E j) r (u j) (hE j)
    rw [hu j,hr] at h
    exact h
  have hterm (j : I) : Δ j^4*(a j)^2 = 4*Γ^2*(⟪Y,b j⟫_ℝ*⟪b j,Y⟫_ℝ) := by
    rw [real_inner_comm Y (b j),hY]
    calc
      _ = (Δ j*(Δ j*a j))^2 := by ring
      _ = _ := by rw [← hFactor]; ring
  have hS := b.summable_inner_mul_inner Y Y
  have hT := b.tsum_inner_mul_inner Y Y
  change Summable (fun j => Δ j^4*(a j)^2) ∧
      (∑' j, Δ j^4*(a j)^2)≤32*Γ^2*
        (Γ^2+4*(∑ l,(g l)^2/Ω l)^2+2*(∑ l,(g l)^2))
  simp_rw [hterm]
  refine ⟨hS.mul_left _,?_⟩
  rw [tsum_mul_left,hT,real_inner_self_eq_norm_sq]
  have hz : ‖Z‖≤1 := (spinZ_norm_le x).trans_eq (by
    change ‖(u i : Fock L)‖=1
    rw [hu i,b.orthonormal.norm_eq_one])
  have h₁ : ‖(-2*Γ : ℝ)‖=2*|Γ| := by rw [Real.norm_eq_abs,abs_mul]; norm_num
  have hNorm : ‖Y‖≤2*|Γ|+2*‖B‖ := by
    rw [hW]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,h₁,show ‖(-2:ℝ)‖=2 by norm_num,
      show ‖spinXLinear B‖=‖B‖ from spinFlipVector_norm B]
    have hZb : (2*|Γ|)*‖Z‖≤2*|Γ| :=
      mul_le_of_le_one_right (mul_nonneg (by norm_num) (abs_nonneg Γ)) hz
    exact add_le_add hZb le_rfl
  have hSq := pow_le_pow_left₀ (norm_nonneg Y) hNorm 2
  have hB := original_ground_bath_field_sq_cap Ω hΩ Γ g b E u hu he i hm
  change ‖B‖^2≤4*(∑ l,(g l)^2/Ω l)^2+2*(∑ l,(g l)^2) at hB
  have hY2 : ‖Y‖^2≤8*(Γ^2+4*(∑ l,(g l)^2/Ω l)^2+2*(∑ l,(g l)^2)) := by
    nlinarith [sq_nonneg (|Γ|-‖B‖),sq_abs Γ]
  nlinarith [mul_le_mul_of_nonneg_left hY2 (show 0≤4*Γ^2 by positivity)]

end SKFock

#print axioms SKFock.original_ground_spin_fourth_cap
