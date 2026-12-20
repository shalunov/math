module

public import SKFockGibbsSpinSecondMoment

@[expose] public section

namespace SKFock

open scoped BigOperators InnerProductSpace

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def rawWardR : RawOp L := rawX * rawZ

noncomputable def rawWardB (g : L → ℝ) : RawOp L := ∑ j, g j • rawSum j

theorem rawH_bracket_lower (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) (j : L) :
    bracket (rawHamiltonian Ω Γ g) (rawLower j) =
      (-Ω j) • rawLower j + (-g j) • rawZ := by
  have he : rawLower j = (1/2 : ℝ) • (rawSum j - rawDifference j) := by
    ext u q
    change rawLower j u q = (1/2:ℝ) *
      ((rawRaise j u q+rawLower j u q)-(rawRaise j u q-rawLower j u q))
    ring
  conv_lhs => rw [he]
  rw [bracket_smul_right,bracket_sub_right,rawH_bracket_sum,rawH_bracket_difference]
  simp only [rawSum,rawDifference,smul_sub,smul_add,smul_smul]
  rw [show (1/2:ℝ)*(2*g j)=g j by ring]
  ext f q
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype L] [DecidableEq L] in
theorem rawWardR_apply (u : Raw L) (q : Index L) :
    rawWardR u q = spinSign (flipEquiv q)*u (flipEquiv q) := rfl

omit [Fintype L] [DecidableEq L] in
theorem rawX_bracket_rawWardR : bracket (rawX : RawOp L) rawWardR = (2:ℝ) • rawZ := by
  ext u q
  change spinSign (flipEquiv (flipEquiv q))*u (flipEquiv (flipEquiv q)) -
    spinSign (flipEquiv q)*u (flipEquiv (flipEquiv q)) = 2*(spinSign q*u q)
  rw [flip_flip,spinSign_flip]
  ring

omit [Fintype L] [DecidableEq L] in
theorem rawZ_bracket_rawWardR : bracket (rawZ : RawOp L) rawWardR = (-2:ℝ) • rawX := by
  ext u q
  change spinSign q * (spinSign (flipEquiv q)*u (flipEquiv q)) -
    spinSign (flipEquiv q)*(spinSign (flipEquiv q)*u (flipEquiv q)) = (-2:ℝ)*u (flipEquiv q)
  rw [spinSign_flip]
  calc
    _ = (-2:ℝ)*(spinSign q)^2*u (flipEquiv q) := by ring
    _ = _ := by rw [spinSign_sq,mul_one]

omit [DecidableEq L] in
theorem rawBath_bracket_rawWardR (Ω : L → ℝ) :
    bracket (rawDiag (energy Ω)) rawWardR = 0 := by
  ext u q
  change energy Ω q * (spinSign (flipEquiv q)*u (flipEquiv q)) -
    spinSign (flipEquiv q)*(energy Ω (flipEquiv q)*u (flipEquiv q)) = 0
  rw [show energy Ω (flipEquiv q)=energy Ω q by rfl]
  ring

omit [Fintype L] in
theorem rawSum_bracket_rawWardR (j : L) : bracket (rawSum j) rawWardR = 0 := by
  have hx : (rawX : RawOp L)*rawSum j=rawSum j*rawX :=
    sub_eq_zero.mp (x_bracket j).1
  have hz : (rawZ : RawOp L)*rawSum j=rawSum j*rawZ :=
    sub_eq_zero.mp (z_bracket j).1
  apply sub_eq_zero.mpr
  change rawSum j*(rawX*rawZ)=(rawX*rawZ)*rawSum j
  calc
    _ = (rawSum j*rawX)*rawZ := (mul_assoc ..).symm
    _ = (rawX*rawSum j)*rawZ := by rw [hx]
    _ = rawX*(rawSum j*rawZ) := mul_assoc ..
    _ = rawX*(rawZ*rawSum j) := by rw [hz]
    _ = _ := (mul_assoc ..).symm

/-- Ground third Ward row before any identification of the force expectation. -/
theorem rawH_bracket_rawWardR (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) :
    bracket (rawHamiltonian Ω Γ g) rawWardR =
      (-2*Γ) • rawZ + (-2:ℝ) • (rawX * rawWardB g) := by
  rw [rawHamiltonian,bracket_add_left,bracket_add_left,rawBath_bracket_rawWardR,zero_add,
    bracket_smul_left,rawX_bracket_rawWardR,smul_smul]
  rw [show (-Γ)*2 = -2*Γ by ring]
  congr 1
  change bracketLeft rawWardR _ = _
  rw [map_sum,rawWardB,Finset.mul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change bracket (g j • (rawZ*rawSum j)) rawWardR =
    (-2:ℝ) • (rawX*(g j • rawSum j))
  rw [bracket_smul_left,bracket_mul_left,rawSum_bracket_rawWardR,rawZ_bracket_rawWardR,
    mul_zero,zero_add,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,mul_comm (g j)]

omit [DecidableEq L] in
theorem rawWardR_power {f : Raw L} {k : ℕ} (hf : PowerDomain k f) :
    PowerDomain k (rawWardR f) := by
  have h : rawWardR f = (fun q => spinSign (flipEquiv q)*f (flipEquiv q)) :=
    funext (rawWardR_apply f)
  rw [h]
  let z (q : Index L) := spinSign q*f q
  have hz : PowerDomain k z := powerDomain_sign hf
  exact powerDomain_flip (u := z) (k := k) hz

theorem rawWardB_power (g : L → ℝ) {f : Raw L} {k : ℕ} (hf : PowerDomain (k+1) f) :
    PowerDomain k (rawWardB g f) := by
  have he : rawWardB g f = (fun q => ∑ j, g j * (raise j f q + lower j f q)) := by
    funext q
    simp only [rawWardB,rawSum,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
      Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,rawRaise_at,rawLower_at]
  rw [he]
  exact powerDomain_sum Finset.univ (fun j q => g j*(raise j f q+lower j f q))
    (fun j _ => powerDomain_smul (powerDomain_add (powerDomain_raise j hf) (powerDomain_lower j hf)) (g j))

noncomputable def wardBathField (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j) (g : L → ℝ)
    (u : bathDomain Ω) : Fock L :=
  ∑ j, g j • (createOn Ω hΩ j u + destroyOn Ω hΩ j u)

theorem rawWardB_exact (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j) (g : L → ℝ)
    (u : bathDomain Ω) (q : Index L) :
    rawWardB g u.1 q=wardBathField Ω hΩ g u q := by
  simp only [rawWardB,rawSum,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
    Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,rawRaise_at,rawLower_at,
    wardBathField,lp.coeFn_sum,lp.coeFn_smul,lp.coeFn_add,createOn_at,destroyOn_at]

omit [Fintype L] [DecidableEq L] in
theorem spinX_inner_both (x y : Fock L) :
    ⟪spinXLinear x, spinXLinear y⟫_ℝ=⟪x,y⟫_ℝ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  simp only [spinX_at]
  exact flipEquiv.tsum_eq (fun q => ⟪x q,y q⟫_ℝ)

end SKFock

#print axioms SKFock.rawH_bracket_lower
#print axioms SKFock.rawH_bracket_rawWardR
#print axioms SKFock.rawWardB_exact
#print axioms SKFock.spinX_inner_both
