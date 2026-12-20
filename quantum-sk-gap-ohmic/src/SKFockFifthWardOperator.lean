module

public import SKFockFifthWardAlgebra
public import SKFockWardFieldQuadratic

@[expose] public section

namespace SKFock

open scoped BigOperators InnerProductSpace

variable {L : Type*} [Fintype L] [DecidableEq L]

theorem rawWardD_power (Ω g : L→ℝ) {f : Raw L} {k : ℕ} (hf : PowerDomain (k+1) f) :
    PowerDomain k (rawWardD Ω g f) := by
  have he : rawWardD Ω g f = fun q=>∑ j,(g j*Ω j)*(raise j f q-lower j f q) := by
    funext q
    simp only [rawWardD,rawDifference,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
      rawRaise_at,rawLower_at]
  rw [he]
  have hsub (j : L) : PowerDomain k (fun q=>raise j f q-lower j f q) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using
      powerDomain_add (powerDomain_raise j hf) (powerDomain_smul (powerDomain_lower j hf) (-1))
  exact powerDomain_sum Finset.univ _ (fun j _ =>powerDomain_smul (hsub j) _)

private theorem wardB_symmetric (Ω : L→ℝ) (hΩ : ∀ j,0<Ω j) (g : L→ℝ)
    (u v : bathDomain Ω) :
    ⟪wardBathField Ω hΩ g u,(v : Fock L)⟫_ℝ =
      ⟪(u : Fock L),wardBathField Ω hΩ g v⟫_ℝ := by
  have h := wardFields_adjoint Ω hΩ g u v
  have h' := wardFields_adjoint Ω hΩ g v u
  rw [wardBathField_ladders,wardBathField_ladders,inner_add_left,inner_add_right,h]
  have h₀ : ⟪wardLowerField Ω hΩ g u,(v : Fock L)⟫_ℝ =
      ⟪(u : Fock L),wardRaiseField Ω hΩ g v⟫_ℝ :=
    (real_inner_comm _ _).trans (h'.symm.trans (real_inner_comm _ _))
  rw [h₀,add_comm]

omit [Fintype L] [DecidableEq L] in
private theorem five_spin_flip_sq (x : Fock L) : spinXLinear (spinXLinear x)=x := by
  apply lp.ext
  funext q
  change x (flipEquiv (flipEquiv q))=x q
  rw [flip_flip]

theorem wardP_symmetric (Ω : L→ℝ) (hΩ : ∀ j,0<Ω j) (g : L→ℝ)
    (u v : bathDomain Ω) :
    ⟪spinXLinear (wardBathField Ω hΩ g u),(v : Fock L)⟫_ℝ =
      ⟪(u : Fock L),spinXLinear (wardBathField Ω hΩ g v)⟫_ℝ := by
  let w := powerTwoInDomain Ω hΩ (rawX v.1)
    (powerDomain_flip (powerDomain_two_of_bathDomain Ω hΩ v))
  have hw : (w : Fock L)=spinXLinear v.1 := by
    apply lp.ext
    funext q
    rfl
  have hComm : wardBathField Ω hΩ g w=spinXLinear (wardBathField Ω hΩ g v) := by
    apply lp.ext
    funext q
    change wardBathField Ω hΩ g w q=wardBathField Ω hΩ g v (flipEquiv q)
    rw [←rawWardB_exact,←rawWardB_exact]
    have h : (rawX : RawOp L)*rawWardB g=rawWardB g*rawX :=
      sub_eq_zero.mp (rawX_bracket_wardB g)
    exact congrArg (fun T : RawOp L=>T v.1 q) h.symm
  calc
    _ = ⟪wardBathField Ω hΩ g u,spinXLinear v.1⟫_ℝ := by
      rw [←spinX_inner_both (wardBathField Ω hΩ g u) (spinXLinear v.1),five_spin_flip_sq]
    _ = _ := by rw [←hw,wardB_symmetric,hComm]

theorem rawWardP_exact (Ω : L→ℝ) (hΩ : ∀ j,0<Ω j) (g : L→ℝ)
    (u : bathDomain Ω) (q : Index L) :
    rawWardP g u.1 q=spinXLinear (wardBathField Ω hΩ g u) q := by
  exact rawWardB_exact Ω hΩ g u (flipEquiv q)

omit [Fintype L] [DecidableEq L] in
private theorem five_bracket_expand (H P : RawOp L) :
    bracket P (bracket H P) = (2:ℝ) • (P*bracket H P)-bracket H (P*P) := by
  simp only [bracket,smul_sub,sub_mul,mul_sub,mul_assoc,two_smul]
  abel

/-- Exact original finite-mode double commutator expectation on an actual
normalized eigenvector. The cubic is still the physical operator cubic;
no Gaussian/path replacement is made by this theorem. -/
theorem original_wardP_energy_exact (Ω : L→ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L→ℝ) (ell : ℝ) (u : bathDomain Ω)
    (he : coupled Ω hΩ Γ g u=ell • u.1) (hn : ‖(u : Fock L)‖=1) :
    ∃ b₃ p : bathDomain Ω,
      ((b₃.1 : Fock L) : Raw L)=rawWardB g (rawWardB g (rawWardB g u.1)) ∧
      p.1=spinXLinear (wardBathField Ω hΩ g u) ∧
      ⟪(p : Fock L),coupled Ω hΩ Γ g p-ell • p.1⟫_ℝ =
        (∑ j,Ω j*(g j)^2)-2*⟪spinZ u.1,(b₃ : Fock L)⟫_ℝ := by
  let H := rawHamiltonian Ω Γ g
  let B := rawWardB g
  let P := rawWardP g
  let C := bracket H P
  let HP : bathDomain Ω →ₗ[ℝ] Fock L := bathAction Ω+perturbation Ω hΩ Γ g
  have hp := original_eigenvector_all_half_powers Ω hΩ Γ g ell u he 5
  have hp4 := powerDomain_mono (by decide : 4≤5) hp
  have hp3 := powerDomain_mono (by decide : 3≤5) hp
  have hb₁ : PowerDomain 4 (B u.1) := rawWardB_power g hp
  have hb₂ : PowerDomain 3 (B (B u.1)) := rawWardB_power g hb₁
  have hb₃ : PowerDomain 2 (B (B (B u.1))) := rawWardB_power g hb₂
  let b₃ := powerTwoInDomain Ω hΩ (B (B (B u.1))) hb₃
  have hb : PowerDomain 2 (P u.1) := rawWardP_power g hp3
  let p := powerTwoInDomain Ω hΩ (P u.1) hb
  have hp' : PowerDomain 2 ((P*P) u.1) := rawWardP_power g (rawWardP_power g hp4)
  let p₂ := powerTwoInDomain Ω hΩ ((P*P) u.1) hp'
  have hw : PowerDomain 2 (C u.1) := by
    rw [show C=bracket (rawHamiltonian Ω Γ g) (rawWardP g) by rfl,rawH_bracket_wardP]
    change PowerDomain 2 (fun q =>
      rawWardD Ω g u.1 (flipEquiv q)+(-2)*(rawWardR (B (B u.1))) q)
    exact powerDomain_add (powerDomain_flip (rawWardD_power Ω g hp3))
      (powerDomain_smul (rawWardR_power (powerDomain_mono (by decide : 2≤3) hb₂)) _)
  let w := powerTwoInDomain Ω hΩ (C u.1) hw
  have hW : w.1=HP p-ell • p.1 := lp.ext
    (comm_against_eigen Ω hΩ Γ g ell u p he P rfl)
  have hpOp : p.1=spinXLinear (wardBathField Ω hΩ g u) :=
    lp.ext (funext (rawWardP_exact Ω hΩ g u))
  have hZero : ⟪(u : Fock L),HP p₂-ell • p₂.1⟫_ℝ=0 := by
    have hSym : ⟪HP u,(p₂ : Fock L)⟫_ℝ=⟪(u : Fock L),HP p₂⟫_ℝ :=
      coupled_symmetric Ω hΩ Γ g u p₂
    have hE : HP u=ell • u.1 := he
    rw [inner_sub_right,real_inner_smul_right,←hSym,hE,real_inner_smul_left,sub_self]
  have hV : (2:ℝ) • spinXLinear (wardBathField Ω hΩ g w) - (HP p₂-ell • p₂.1) =
      (2 * ∑ j,Ω j*(g j)^2) • (u : Fock L) - (4:ℝ) • spinZ b₃.1 := by
    apply lp.ext
    funext q
    have hh := congrArg (fun T : RawOp L=>T u.1 q) (rawWardP_double_bracket Ω Γ g)
    change bracket P C u.1 q = _ at hh
    rw [show C=bracket H P by rfl,five_bracket_expand] at hh
    have hPq := rawWardP_exact Ω hΩ g w q
    have hPQ : bracket H (P*P) u.1 q=(HP p₂-ell • p₂.1) q :=
      congrFun (comm_against_eigen Ω hΩ Γ g ell u p₂ he (P*P) rfl) q
    change (2:ℝ)*P w.1 q-bracket H (P*P) u.1 q =
      (2 * ∑ j,Ω j*(g j)^2)*u.1 q-4*(spinSign q*((B^3) u.1 q)) at hh
    change (2:ℝ)*spinXLinear (wardBathField Ω hΩ g w) q-(HP p₂-ell • p₂.1) q =
      (2 * ∑ j,Ω j*(g j)^2)*u.1 q-4*spinZ b₃.1 q
    rw [←hPq,←hPQ]
    change (2:ℝ)*P w.1 q-bracket H (P*P) u.1 q =
      (2 * ∑ j,Ω j*(g j)^2)*u.1 q-4*(spinSign q*(B (B (B u.1)) q))
    have hBcube : (B^3 : RawOp L) u.1 q=B (B (B u.1)) q := by
      rw [show (3:ℕ)=2+1 by decide,pow_succ,pow_two]
      rfl
    rw [hBcube] at hh
    exact hh
  have hSpin : ⟪(u : Fock L),spinZ b₃.1⟫_ℝ=⟪spinZ u.1,(b₃ : Fock L)⟫_ℝ := by
    simp only [lp.inner_eq_tsum,Real.inner_apply,spinZ_at]
    exact tsum_congr (fun q=>by ring)
  have hz := congrArg (fun v : Fock L=>⟪(u : Fock L),v⟫_ℝ) hV
  simp only [inner_sub_right,real_inner_smul_right] at hZero hz
  rw [hZero,sub_zero,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,
    hSpin,←wardP_symmetric Ω hΩ g u w,←hpOp,hW] at hz
  refine ⟨b₃,p,rfl,hpOp,?_⟩
  change ⟪(p : Fock L),HP p-ell • p.1⟫_ℝ=_
  linarith

end SKFock

#print axioms SKFock.wardP_symmetric
#print axioms SKFock.original_wardP_energy_exact
