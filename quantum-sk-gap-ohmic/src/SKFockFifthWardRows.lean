module

public import SKFockFifthWardAlgebra
public import SKFockThirdWardMoment

@[expose] public section

namespace SKFock

open scoped BigOperators InnerProductSpace

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- The actual finite-frequency spectral fifth moment is the original
H−E quadratic form on the exact second spin derivative. This endpoint
needs no polynomial Mehler mark, and its signed cubic form is separate. -/
theorem original_spin_fifth_form (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) :
    ∃ p : bathDomain Ω,
      p.1=spinXLinear (wardBathField Ω hΩ g (u i)) ∧
      let a (j : I) := fockEntry Ω hΩ b u none i j
      let m (j : I) := (E j-E i)^5*(a j)^2
      Summable m ∧ (∑' j,m j)=
        16*Γ^4*(∑' j,(E j-E i)*(a j)^2) -
        64*Γ^4*⟪spinZ (u i : Fock L),wardBathField Ω hΩ g (u i)⟫_ℝ +
        16*Γ^2*⟪(p : Fock L),coupled Ω hΩ Γ g p-E i • p.1⟫_ℝ := by
  let x : Fock L := u i
  let Z := spinZ x
  let W := spinXLinear Z
  let B := wardBathField Ω hΩ g (u i)
  let a (j : I) := fockEntry Ω hΩ b u none i j
  let Δ (j : I) := E j-E i
  let H : bathDomain Ω →ₗ[ℝ] Fock L := bathAction Ω+perturbation Ω hΩ Γ g
  let Lag : bathDomain Ω →ₗ[ℝ] Fock L := H-E i • (bathDomain Ω).subtype
  have hLag (v : bathDomain Ω) : Lag v=H v-E i • (v : Fock L) := rfl
  have hE (j : I) : H (u j) = E j • (u j : Fock L) := (hu j).symm ▸ he j
  have hp := original_eigenvector_all_half_powers Ω hΩ Γ g (E i) (u i) (hE i) 3
  let v := powerTwoInDomain Ω hΩ (rawZ (u i).1) (rawObserved_power Ω none hp)
  let r := powerTwoInDomain Ω hΩ (rawWardR (u i).1)
    (rawWardR_power (powerDomain_mono (by decide : 2≤3) hp))
  let p := powerTwoInDomain Ω hΩ (rawWardP g (u i).1) (rawWardP_power g hp)
  have hV : v.1=Z := lp.ext (funext (rawObserved_exact Ω hΩ none (u i)))
  have hR : r.1=W := lp.ext (funext (rawWardR_apply (u i).1))
  have hP : p.1=spinXLinear B := by
    apply lp.ext
    funext q
    change rawWardB g (u i).1 (flipEquiv q)=B (flipEquiv q)
    exact rawWardB_exact Ω hΩ g (u i) _
  have hZ : Lag v=(-2*Γ) • W := by
    have h := comm_against_eigen Ω hΩ Γ g (E i) (u i) v (hE i) rawZ rfl
    rw [rawH_spin_bracket] at h
    exact lp.ext h.symm
  have hW : Lag r=(-2*Γ) • Z+(-2:ℝ) • p.1 := by
    have h := comm_against_eigen Ω hΩ Γ g (E i) (u i) r (hE i) rawWardR rfl
    rw [rawH_bracket_rawWardR] at h
    exact lp.ext h.symm
  have hRow (y : bathDomain Ω) (j : I) :
      ⟪Lag y,b j⟫_ℝ=Δ j*⟪(y : Fock L),b j⟫_ℝ := by
    have h := inner_comm_shift Ω hΩ Γ g (E i) (E j) y (u j) (hE j)
    rw [hu j] at h
    exact h
  have hAZ (j : I) : ⟪Z,b j⟫_ℝ=a j := real_inner_comm _ _
  let y : bathDomain Ω := (4*Γ^2) • v+(4*Γ) • p
  have hY : y.1=(4*Γ^2) • Z+(4*Γ) • p.1 := by
    change (4*Γ^2) • v.1+(4*Γ) • p.1=_
    rw [hV]
  have hYRow (j : I) : ⟪(y : Fock L),b j⟫_ℝ=Δ j^2*a j := by
    have hv := hRow v j
    have hr := hRow r j
    rw [hZ,real_inner_smul_left,hV,hAZ] at hv
    rw [hW,inner_add_left,real_inner_smul_left,real_inner_smul_left,hR,hAZ] at hr
    rw [hY,inner_add_left,real_inner_smul_left,real_inner_smul_left,hAZ]
    calc
      _ = (-2*Γ)*((-2*Γ)*a j+(-2)*⟪(p : Fock L),b j⟫_ℝ) := by ring
      _ = _ := by rw [hr]; linear_combination Δ j * hv
  have hterm (j : I) : Δ j^5*(a j)^2 =
      ⟪(y : Fock L),b j⟫_ℝ * ⟪b j,Lag y⟫_ℝ := by
    have hh : ⟪b j,Lag y⟫_ℝ=⟪Lag y,b j⟫_ℝ := real_inner_comm _ _
    rw [hh,hRow,hYRow]
    ring
  have hM : (∑' j, Δ j*(a j)^2)=⟪Z,Lag v⟫_ℝ := by
    have hterm' (j : I) : Δ j*(a j)^2=⟪Z,b j⟫_ℝ*⟪b j,Lag v⟫_ℝ := by
      have hh : ⟪b j,Lag v⟫_ℝ=⟪Lag v,b j⟫_ℝ := real_inner_comm _ _
      rw [hh,hRow,hV,hAZ]
      ring
    simp_rw [hterm',b.tsum_inner_mul_inner]
  have hCross₁ : ⟪Lag v,(p : Fock L)⟫_ℝ=
      (-2*Γ)*⟪Z,B⟫_ℝ := by
    rw [hZ,real_inner_smul_left,hP]
    change (-2*Γ)*⟪spinXLinear Z,spinXLinear B⟫_ℝ=_
    rw [spinX_inner_both]
  have hCross₂ : ⟪Z,Lag p⟫_ℝ=⟪Lag v,(p : Fock L)⟫_ℝ := by
    have hSym : ⟪H v,(p : Fock L)⟫_ℝ=⟪(v : Fock L),H p⟫_ℝ :=
      coupled_symmetric Ω hΩ Γ g v p
    rw [←hV,hLag,hLag,inner_sub_right,inner_sub_left,real_inner_smul_right,real_inner_smul_left,hSym]
  have hCrossRev : ⟪(p : Fock L),Lag v⟫_ℝ=(-2*Γ)*⟪Z,B⟫_ℝ :=
    (real_inner_comm _ _).trans hCross₁
  refine ⟨p,hP,?_⟩
  change Summable (fun j=> Δ j^5*(a j)^2) ∧
    (∑' j, Δ j^5*(a j)^2)=16*Γ^4*(∑' j,Δ j*(a j)^2)-
      64*Γ^4*⟪Z,B⟫_ℝ+16*Γ^2*⟪(p : Fock L),Lag p⟫_ℝ
  simp_rw [hterm]
  refine ⟨b.summable_inner_mul_inner y.1 (Lag y),?_⟩
  rw [b.tsum_inner_mul_inner,hM,hY]
  have hLin : Lag y=(4*Γ^2) • Lag v+(4*Γ) • Lag p := by simp only [y,map_add,map_smul]
  rw [hLin,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,hCross₂,hCross₁,hCrossRev]
  ring

end SKFock

#print axioms SKFock.original_spin_fifth_form
