module
public import SKNativeR102CertificateFormulas
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open SKCold.R102Threshold
open scoped Classical
namespace SKCold.Deficit

/-- Exact source conversion from the actual second/third/fifth Ward
data and the envelope Q/T bounds into the three permitted rational
allowances at the literal test rate g. No inequalities on unrelated
model moments enter. -/
theorem r102_ward_allowances {M N P Q T : ℝ} (hM : 0<M)
    (hk₀ : 0<kLower M)
    (hQlo : 2-32*(r M)/(15*Real.pi)≤Q)
    (hQhi : Q≤8*(r M)/(15*Real.pi))
    (hThi : T≤12*(r M)/(35*Real.pi))
    (hThird : N=4*G*M+16*G*Q)
    (hFifth : P≤(16*G^2+16*G)*M+(128*G^2+192*G)*Q+64*G*T) :
    kLower M≤N/M^2-2 ∧ N/M^2-2≤kUpper M ∧
      P/M^2-M-N^2/M^3≤LUpper M := by
  let ρ := r M
  have hρ : 0<ρ := Real.sqrt_pos.mpr hM
  have hρ2 : ρ^2=M := Real.sq_sqrt hM.le
  have hπ : 0<Real.pi := Real.pi_pos
  let D := A*M+C0-B*ρ
  let W := (16*G^2+16*G)*M+U*ρ
  have hG : 0≤G := sq_nonneg g
  have h16 : 0≤16*G := by positivity
  have h128 : 0≤128*G^2+192*G := by positivity
  have h64 : 0≤64*G := by positivity
  have hnlo : D≤N := by
    have h := mul_le_mul_of_nonneg_left hQlo h16
    rw [hThird]
    unfold D A C0 B
    change 4*G*M+32*G-(512*G/(15*Real.pi))*ρ≤_
    have he : 16*G*(2-32*ρ/(15*Real.pi))=32*G-(512*G/(15*Real.pi))*ρ := by ring
    change 16*G*(2-32*ρ/(15*Real.pi))≤16*G*Q at h
    rw [he] at h
    linarith only [h]
  have hkd : kLower M=D/M^2-2 := by
    change A/ρ^2+C0/ρ^4-B/ρ^3-2=(A*M+C0-B*ρ)/M^2-2
    rw [←hρ2]
    field_simp [hρ.ne']
  have hkU : kUpper M=(4*G*M+16*G*(8*ρ/(15*Real.pi)))/M^2-2 := by
    change A/ρ^2+128*G/(15*Real.pi*ρ^3)-2=(4*G*M+16*G*(8*ρ/(15*Real.pi)))/M^2-2
    unfold A
    rw [←hρ2]
    field_simp [hρ.ne',hπ.ne']
    ring
  have hW : P≤W := by
    have hQ := mul_le_mul_of_nonneg_left hQhi h128
    have hT := mul_le_mul_of_nonneg_left hThi h64
    have hh : (128*G^2+192*G)*(8*ρ/(15*Real.pi))+64*G*(12*ρ/(35*Real.pi))=U*ρ := by
      unfold U
      ring
    unfold W
    exact hFifth.trans (by calc
      _ ≤ (16*G^2+16*G)*M+((128*G^2+192*G)*(8*ρ/(15*Real.pi))+64*G*(12*ρ/(35*Real.pi))) := by linarith only [hQ,hT]
      _ = _ := by rw [hh])
  have hLW : LUpper M=W/M^2-M-D^2/M^3 := by
    change 16*G/ρ^2+(U+2*A*B)/ρ^3-(B^2+2*A*C0)/ρ^4+
      2*B*C0/ρ^5-C0^2/ρ^6-ρ^2=((16*G^2+16*G)*M+U*ρ)/M^2-M-(A*M+C0-B*ρ)^2/M^3
    rw [←hρ2]
    unfold A
    field_simp [hρ.ne']
    ring
  have hd : 0<D := by
    rw [hkd] at hk₀
    have hv : 0<D/M^2 := by linarith only [hk₀]
    exact (div_pos_iff.mp hv).resolve_right (fun h=>not_lt_of_ge (sq_nonneg M) h.2) |>.1
  have hN : D^2≤N^2 := pow_le_pow_left₀ hd.le hnlo _
  refine ⟨?_,?_,?_⟩
  · rw [hkd]
    exact sub_le_sub (div_le_div_of_nonneg_right hnlo (sq_nonneg _)) le_rfl
  · rw [hkU,hThird]
    exact sub_le_sub
      (div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQhi h16)) (sq_nonneg _)) le_rfl
  · rw [hLW]
    have h₁ := div_le_div_of_nonneg_right hW (sq_nonneg M)
    have h₂ := div_le_div_of_nonneg_right hN (pow_nonneg hM.le 3)
    linarith only [h₁,h₂]

end SKCold.Deficit
end
#print axioms SKCold.Deficit.r102_ward_allowances
