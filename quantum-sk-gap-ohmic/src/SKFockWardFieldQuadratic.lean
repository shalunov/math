module

public import SKFockThirdWardRows

@[expose] public section

namespace SKFock

open scoped InnerProductSpace BigOperators

variable {I L : Type*} [Fintype L] [DecidableEq L]

noncomputable def rawWardLower (g : L → ℝ) : RawOp L := ∑ j, g j • rawLower j
noncomputable def rawWardRaise (g : L → ℝ) : RawOp L := ∑ j, g j • rawRaise j

private noncomputable def rightWardBracket (A : RawOp L) : RawOp L →ₗ[ℝ] RawOp L where
  toFun B := bracket A B
  map_add' B C := bracket_add_right A B C
  map_smul' s B := bracket_smul_right A B s

omit [Fintype L] in
private theorem wardCCR_cross (j k : L) (h : j≠k) : bracket (rawLower j) (rawRaise k)=0 := by
  unfold bracket rawLower rawRaise
  rw [coordOp_comm h,sub_self]

private theorem wardCCR_single (g : L → ℝ) (j : L) :
    bracket (rawLower j) (rawWardRaise g) = g j • (1 : RawOp L) := by
  change rightWardBracket (rawLower j) _ = _
  rw [rawWardRaise,map_sum,Finset.sum_eq_single j]
  · change bracket (rawLower j) (g j • rawRaise j) = _
    rw [bracket_smul_right,raw_ccr_exact]
  · intro k _ hk
    change bracket (rawLower j) (g k • rawRaise k) = 0
    rw [bracket_smul_right,wardCCR_cross j k hk.symm,smul_zero]
  · simp

/-- The collective creation/annihilation CCR keeps Σ g², not (Σ |g|)². -/
theorem rawWard_weighted_ccr (g : L → ℝ) :
    bracket (rawWardLower g) (rawWardRaise g) = (∑ j, (g j)^2) • (1 : RawOp L) := by
  change bracketLeft (rawWardRaise g) _ = _
  rw [rawWardLower,map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  change bracket (g j • rawLower j) (rawWardRaise g) = _
  rw [bracket_smul_left,wardCCR_single,smul_smul,pow_two]

theorem rawWardLower_power (g : L → ℝ) {f : Raw L} {k : ℕ} (hf : PowerDomain (k+1) f) :
    PowerDomain k (rawWardLower g f) := by
  have he : rawWardLower g f = (fun q => ∑ j, g j * lower j f q) := by
    funext q
    simp only [rawWardLower,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,rawLower_at]
  rw [he]
  exact powerDomain_sum Finset.univ (fun j q => g j*lower j f q)
    (fun j _ => powerDomain_smul (powerDomain_lower j hf) (g j))

theorem rawWardRaise_power (g : L → ℝ) {f : Raw L} {k : ℕ} (hf : PowerDomain (k+1) f) :
    PowerDomain k (rawWardRaise g f) := by
  have he : rawWardRaise g f = (fun q => ∑ j, g j * raise j f q) := by
    funext q
    simp only [rawWardRaise,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,rawRaise_at]
  rw [he]
  exact powerDomain_sum Finset.univ (fun j q => g j*raise j f q)
    (fun j _ => powerDomain_smul (powerDomain_raise j hf) (g j))

noncomputable def wardLowerField (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j) (g : L → ℝ)
    (u : bathDomain Ω) : Fock L := ∑ j, g j • destroyOn Ω hΩ j u

noncomputable def wardRaiseField (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j) (g : L → ℝ)
    (u : bathDomain Ω) : Fock L := ∑ j, g j • createOn Ω hΩ j u

theorem rawWardLower_exact (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j) (g : L → ℝ)
    (u : bathDomain Ω) (q : Index L) : rawWardLower g u.1 q=wardLowerField Ω hΩ g u q := by
  simp only [rawWardLower,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,rawLower_at,wardLowerField,lp.coeFn_sum,lp.coeFn_smul,destroyOn_at]

theorem rawWardRaise_exact (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j) (g : L → ℝ)
    (u : bathDomain Ω) (q : Index L) : rawWardRaise g u.1 q=wardRaiseField Ω hΩ g u q := by
  simp only [rawWardRaise,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,rawRaise_at,wardRaiseField,lp.coeFn_sum,lp.coeFn_smul,createOn_at]

theorem wardBathField_ladders (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j) (g : L → ℝ)
    (u : bathDomain Ω) : wardBathField Ω hΩ g u=wardRaiseField Ω hΩ g u+wardLowerField Ω hΩ g u := by
  simp only [wardBathField,wardRaiseField,wardLowerField,smul_add,Finset.sum_add_distrib]

theorem wardFields_adjoint (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j) (g : L → ℝ)
    (u v : bathDomain Ω) : ⟪wardRaiseField Ω hΩ g u,(v : Fock L)⟫_ℝ =
      ⟪(u : Fock L),wardLowerField Ω hΩ g v⟫_ℝ := by
  unfold wardRaiseField wardLowerField
  rw [sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left,RCLike.conj_to_real,inner_smul_right]
  congr 1
  exact creator_annihilator_adjoint_identity j u.1 v.1
    (bathDomain_to_modeDomain Ω hΩ j u) (bathDomain_to_modeDomain Ω hΩ j v)

theorem wardFields_norm_sq_ccr (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j) (g : L → ℝ)
    (u : bathDomain Ω) (hp : PowerDomain 3 (u.1 : Raw L)) :
    ‖wardRaiseField Ω hΩ g u‖^2=‖wardLowerField Ω hΩ g u‖^2+(∑ j,(g j)^2)*‖(u : Fock L)‖^2 := by
  let c := powerTwoInDomain Ω hΩ (rawWardRaise g u.1) (rawWardRaise_power g hp)
  let a := powerTwoInDomain Ω hΩ (rawWardLower g u.1) (rawWardLower_power g hp)
  have hc : c.1=wardRaiseField Ω hΩ g u := lp.ext (funext (rawWardRaise_exact Ω hΩ g u))
  have ha : a.1=wardLowerField Ω hΩ g u := lp.ext (funext (rawWardLower_exact Ω hΩ g u))
  have hcomm : wardLowerField Ω hΩ g c - wardRaiseField Ω hΩ g a =
      (∑ j,(g j)^2) • (u : Fock L) := by
    apply lp.ext
    funext q
    simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    rw [←rawWardLower_exact,←rawWardRaise_exact]
    have h := congrArg (fun F : RawOp L => F (u.1 : Raw L) q) (rawWard_weighted_ccr g)
    exact h
  have hC := wardFields_adjoint Ω hΩ g u c
  have hA := wardFields_adjoint Ω hΩ g a u
  rw [hc,real_inner_self_eq_norm_sq] at hC
  rw [ha,real_inner_self_eq_norm_sq,real_inner_comm (u : Fock L) (wardRaiseField Ω hΩ g a)] at hA
  have hh := congrArg (fun f : Fock L => ⟪(u : Fock L),f⟫_ℝ) hcomm
  rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,←hC,hA] at hh
  linarith

/-- A frequency-cutoff-uniform quadratic bound independent of
true circle matching, high frequency moments, and number of modes. -/
theorem original_ground_bath_field_sq_cap (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) (hm : ∀ j, E i≤E j) :
    ‖wardBathField Ω hΩ g (u i)‖^2 ≤ 4*(∑ l, (g l)^2/Ω l)^2+2*(∑ l,(g l)^2) := by
  let a := wardLowerField Ω hΩ g (u i)
  let c := wardRaiseField Ω hΩ g (u i)
  let S := ∑ l, (g l)^2/Ω l
  let M := ∑ l,(g l)^2
  have ha : ‖a‖≤S := by
    unfold a wardLowerField S
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro l _
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |g l| * (|g l|/Ω l) := mul_le_mul_of_nonneg_left
        (original_ground_lower_norm Ω hΩ Γ g b E u hu he i hm l) (abs_nonneg _)
      _ = _ := by rw [←sq_abs (g l)]; ring
  have hE : coupled Ω hΩ Γ g (u i)=E i • (u i : Fock L) := (hu i).symm ▸ he i
  have hp := original_eigenvector_all_half_powers Ω hΩ Γ g (E i) (u i) hE 3
  have hc := wardFields_norm_sq_ccr Ω hΩ g (u i) hp
  rw [hu i,b.orthonormal.norm_eq_one,one_pow,mul_one] at hc
  have hc' : ‖c‖^2=‖a‖^2+M := hc
  have hca := pow_le_pow_left₀ (norm_nonneg (c+a)) (norm_add_le c a) 2
  have hSa := pow_le_pow_left₀ (norm_nonneg a) ha 2
  change ‖wardBathField Ω hΩ g (u i)‖^2≤4*S^2+2*M
  rw [wardBathField_ladders]
  change ‖c+a‖^2≤4*S^2+2*M
  nlinarith [sq_nonneg (‖c‖-‖a‖)]

end SKFock

#print axioms SKFock.rawWard_weighted_ccr
#print axioms SKFock.wardFields_norm_sq_ccr
#print axioms SKFock.original_ground_bath_field_sq_cap
