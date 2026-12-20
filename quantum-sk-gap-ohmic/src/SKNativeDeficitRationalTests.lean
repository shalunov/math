module
public import SKNativeDeficitRationalIntegrals

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Deficit

private theorem testPole_pos {a : ℝ} (ha : 0<a) (s : ℝ) : 0<pole a s :=
  add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos ha)

private theorem invPole_values {c : ℝ} (hc : 0<c) :
    (∫ s,invPole c 2 s ∂half)=Real.pi/(4*c^3) ∧
    (∫ s,invPole c 3 s ∂half)=3*Real.pi/(16*c^5) ∧
    (∫ s,invPole c 4 s ∂half)=5*Real.pi/(32*c^7) := by
  have h₀ := (invPole_single hc).2
  have h₁ := invPole_recur hc 0
  have h₂ := invPole_recur hc 1
  have h₃ := invPole_recur hc 2
  norm_num at h₁ h₂ h₃
  have e₁ : (∫ s,invPole c 2 s ∂half)=Real.pi/(4*c^3) := by
    rw [h₁,h₀]
    field_simp [hc.ne']
    norm_num
  have e₂ : (∫ s,invPole c 3 s ∂half)=3*Real.pi/(16*c^5) := by
    rw [h₂,e₁]
    field_simp [hc.ne']
    norm_num
  have e₃ : (∫ s,invPole c 4 s ∂half)=5*Real.pi/(32*c^7) := by
    rw [h₃,e₂]
    field_simp [hc.ne']
    norm_num
  exact ⟨e₁,e₂,e₃⟩

theorem mixPole_values {a c : ℝ} (ha : 0<a) (hc : 0<c) (hac : a≠c) :
    (∫ s,mixPole a c 3 s ∂half)=Real.pi*(a+3*c)/(16*c^3*(a+c)^3) ∧
    (∫ s,mixPole a c 4 s ∂half)=
       Real.pi/(32*c^5*(a+c)^2)+Real.pi/(16*c^4*(a+c)^3)+Real.pi/(16*c^3*(a+c)^4) := by
  have hd : 0<a+c := add_pos ha hc
  have hsub : a^2-c^2≠0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hd.ne' (sub_ne_zero.mpr hac)
  obtain ⟨e₂,e₃,e₄⟩ := invPole_values hc
  have j₁ := mixPole_one ha hc hac
  have h₂ := mixPole_recur ha hc 0
  have h₃ := mixPole_recur ha hc 1
  have h₄ := mixPole_recur ha hc 2
  norm_num at h₂ h₃ h₄
  have j₂ : (∫ s,mixPole a c 2 s ∂half)=Real.pi/(4*c*(a+c)^2) := by
    apply (mul_left_cancel₀ hsub)
    rw [h₂,(invPole_single hc).2,e₂,j₁]
    field_simp [hc.ne',hd.ne']
    ring
  have j₃ : (∫ s,mixPole a c 3 s ∂half)=Real.pi*(a+3*c)/(16*c^3*(a+c)^3) := by
    apply (mul_left_cancel₀ hsub)
    rw [h₃,e₂,e₃,j₂]
    field_simp [hc.ne',hd.ne']
    ring
  have j₄' : (∫ s,mixPole a c 4 s ∂half)=
      Real.pi*(a^2+4*a*c+5*c^2)/(32*c^5*(a+c)^4) := by
    apply (mul_left_cancel₀ hsub)
    rw [h₄,e₃,e₄,j₃]
    field_simp [hc.ne',hd.ne']
    ring
  have j₄ : (∫ s,mixPole a c 4 s ∂half)=
       Real.pi/(32*c^5*(a+c)^2)+Real.pi/(16*c^4*(a+c)^3)+Real.pi/(16*c^3*(a+c)^4) := by
    rw [j₄']
    field_simp [hc.ne',hd.ne']
    ring
  exact ⟨j₃,j₄⟩

def triplePole (a b c s : ℝ) : ℝ := s^2/(pole a s*pole b s*pole c s)

theorem triplePole_values {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    Integrable (triplePole a b c) half ∧ Integrable (fun s=>s^2*triplePole a b c s) half ∧
    (∫ s,triplePole a b c s ∂half)=Real.pi/(2*(a+b)*(b+c)*(a+c)) ∧
    (∫ s,s^2*triplePole a b c s ∂half)=Real.pi/(2*(a+b)*(b+c)*(a+c))*(a*b+a*c+b*c) := by
  have hAB := (add_pos ha hb).ne'
  have hAC := (add_pos ha hc).ne'
  have hBC := (add_pos hb hc).ne'
  have hh : c^2-b^2≠0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (add_pos hc hb).ne' (sub_ne_zero.mpr (Ne.symm hbc))
  have h₁ (s : ℝ) : triplePole a b c s=(mixPole a b 1 s-mixPole a c 1 s)/(c^2-b^2) := by
    unfold triplePole mixPole
    rw [pow_one,pow_one]
    field_simp [hh,(testPole_pos ha s).ne',(testPole_pos hb s).ne',(testPole_pos hc s).ne']
    unfold pole
    ring
  have h₂ (s : ℝ) : s^2*triplePole a b c s=mixPole a b 1 s-c^2*triplePole a b c s := by
    unfold triplePole mixPole
    rw [pow_one]
    field_simp [(testPole_pos ha s).ne',(testPole_pos hb s).ne',(testPole_pos hc s).ne']
    unfold pole
    ring
  have hiAB : Integrable (mixPole a b 1) half := mixPole_integrable ha hb 0
  have hiAC : Integrable (mixPole a c 1) half := mixPole_integrable ha hc 0
  have hi₁ : Integrable (triplePole a b c) half := ((hiAB.sub hiAC).div_const _).congr
    (Eventually.of_forall fun s=>(h₁ s).symm)
  have hi₂ : Integrable (fun s=>s^2*triplePole a b c s) half :=
    (hiAB.sub (hi₁.const_mul (c^2))).congr (Eventually.of_forall fun s=>(h₂ s).symm)
  have hInt₁ : (∫ s,triplePole a b c s ∂half)=Real.pi/(2*(a+b)*(b+c)*(a+c)) := by
    simp_rw [h₁]
    rw [integral_div,integral_sub hiAB hiAC,mixPole_one ha hb hab,mixPole_one ha hc hac]
    field_simp [hh,hAB,hAC,hBC]
    ring
  refine ⟨hi₁,hi₂,hInt₁,?_⟩
  simp_rw [h₂]
  rw [integral_sub hiAB (hi₁.const_mul (c^2)),integral_const_mul,hInt₁,mixPole_one ha hb hab]
  field_simp [hAB,hAC,hBC]
  ring

theorem mixPole_fourth_weighted {a c : ℝ} (ha : 0<a) (hc : 0<c) (hac : a≠c) :
    Integrable (fun s=>s^2*mixPole a c 4 s) half ∧
    (∫ s,s^2*mixPole a c 4 s ∂half)=
      Real.pi/(32*c^3*(a+c)^2)+Real.pi*a/(16*c^2*(a+c)^4) := by
  have he (s : ℝ) : s^2*mixPole a c 4 s=mixPole a c 3 s-c^2*mixPole a c 4 s := by
    unfold mixPole
    rw [show (4:ℕ)=3+1 by decide,pow_succ]
    field_simp [(testPole_pos ha s).ne',(testPole_pos hc s).ne']
    unfold pole
    ring
  have h₃ : Integrable (mixPole a c 3) half := mixPole_integrable ha hc 2
  have h₄ : Integrable (mixPole a c 4) half := mixPole_integrable ha hc 3
  refine ⟨(h₃.sub (h₄.const_mul _)).congr (Eventually.of_forall fun s=>(he s).symm),?_⟩
  simp_rw [he]
  obtain ⟨e₃,e₄⟩ := mixPole_values ha hc hac
  rw [integral_sub h₃ (h₄.const_mul (c^2)),integral_const_mul,e₃,e₄]
  field_simp [hc.ne',(add_pos ha hc).ne']
  ring

open SKCold.R102Threshold

def physicalTest (M s : ℝ) : ℝ :=
  kLower M*M^2*triplePole (a M) (b M) (c M) s+3*kLower M*M^4*mixPole (a M) (c M) 4 s

theorem exact_r102_test_integrals {M : ℝ} (ha : 0<a M) (hb : 0<b M) (hc : 0<c M)
    (hAB : a M≠b M) (hAC : a M≠c M) (hBC : b M≠c M) :
    Integrable (physicalTest M) half ∧ Integrable (fun s=>s^2*physicalTest M s) half ∧
    (∫ s,physicalTest M s ∂half)=I0 M ∧
    (∫ s,s^2*physicalTest M s ∂half)=I2 M := by
  obtain ⟨h₀,h₂,e₀,e₂⟩ := triplePole_values ha hb hc hAB hAC hBC
  have j₀ : Integrable (mixPole (a M) (c M) 4) half := mixPole_integrable ha hc 3
  have ej₀ := (mixPole_values ha hc hAC).2
  obtain ⟨j₂,ej₂⟩ := mixPole_fourth_weighted ha hc hAC
  have he (s : ℝ) : s^2*physicalTest M s=
      (kLower M*M^2)*(s^2*triplePole (a M) (b M) (c M) s)+
      (3*kLower M*M^4)*(s^2*mixPole (a M) (c M) 4 s) := by unfold physicalTest; ring
  refine ⟨(h₀.const_mul _).add (j₀.const_mul _),
    ((h₂.const_mul _).add (j₂.const_mul _)).congr (Eventually.of_forall fun s=>(he s).symm),?_,?_⟩
  · unfold physicalTest I0 B0 J0 d
    rw [integral_add (h₀.const_mul _) (j₀.const_mul _),integral_const_mul,integral_const_mul,e₀,ej₀]
    ring
  · simp_rw [he]
    unfold I2 B2 B0 J2 d
    rw [integral_add (h₂.const_mul _) (j₂.const_mul _),integral_const_mul,integral_const_mul,e₂,ej₂]
    ring

end SKCold.Deficit
end
#print axioms SKCold.Deficit.exact_r102_test_integrals
