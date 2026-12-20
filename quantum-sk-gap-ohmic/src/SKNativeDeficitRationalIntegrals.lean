module
public import SKNativeDeficitLorentz
public import SKNativeR102CertificateFormulas

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Deficit

def pole (c s : ℝ) : ℝ := s^2+c^2
def invPole (c : ℝ) (n : ℕ) (s : ℝ) : ℝ := 1/(pole c s)^n
def mixPole (a c : ℝ) (n : ℕ) (s : ℝ) : ℝ := s^2/(pole a s * (pole c s)^n)

private theorem pole_pos {c : ℝ} (hc : 0<c) (s : ℝ) : 0<pole c s :=
  add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hc)

private theorem invPole_nonneg (c : ℝ) (n : ℕ) (s : ℝ) : 0 ≤ invPole c n s := by
  unfold invPole pole
  positivity

theorem invPole_single {c : ℝ} (hc : 0<c) :
    Integrable (invPole c 1) half ∧ (∫ s, invPole c 1 s ∂half)=Real.pi/(2*c) := by
  have hi := (lorentz_slice hc).1.const_mul (1/(2*c))
  have he (s : ℝ) : (1/(2*c))*lorentz c s=invPole c 1 s := by
    unfold invPole pole lorentz
    rw [pow_one]
    field_simp
  refine ⟨hi.congr (Eventually.of_forall he),?_⟩
  simp_rw [←he]
  rw [integral_const_mul,(lorentz_slice hc).2]
  ring

theorem invPole_integrable {c : ℝ} (hc : 0<c) (n : ℕ) :
    Integrable (invPole c (n+1)) half := by
  refine ((invPole_single hc).1.const_mul ((c^2)^n)⁻¹).mono'
    ((measurable_const.div (((measurable_id.pow_const 2).add measurable_const).pow_const _)).aestronglyMeasurable)
    (Eventually.of_forall fun s=>?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (invPole_nonneg _ _ _)]
  have hc' : 0<c^2 := sq_pos_of_pos hc
  have hp := pole_pos hc s
  have hh : (c^2)^n≤(pole c s)^n := pow_le_pow_left₀ hc'.le
    (by unfold pole; linarith only [sq_nonneg s]) _
  unfold invPole
  rw [inv_mul_eq_div,pow_one,pow_succ,div_div,mul_comm (pole c s) ((c^2)^n)]
  exact one_div_le_one_div_of_le (mul_pos (pow_pos hc' _) hp) (mul_le_mul_of_nonneg_right hh hp.le)

private theorem oddPole_tendsto {c : ℝ} (hc : 0<c) (n : ℕ) :
    Tendsto (fun s : ℝ=>s/(pole c s)^(n+1)) atTop (𝓝 0) := by
  have hQ : Tendsto (fun s : ℝ=>((c^2)^n)⁻¹*s⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ=>s⁻¹) atTop (𝓝 0)).const_mul ((c^2)^n)⁻¹
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact div_nonneg hs.le (pow_nonneg (pole_pos hc s).le _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have hp := pole_pos hc s
    have hc' : 0<c^2 := sq_pos_of_pos hc
    have hD : c^2≤pole c s := by unfold pole; linarith only [sq_nonneg s]
    have hh : ((c^2)^n)*s^2≤(pole c s)^(n+1) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hc'.le hD _) (by unfold pole; linarith only [sq_nonneg c])
        (sq_nonneg s) (pow_nonneg hp.le _)
    rw [←mul_inv,←one_div]
    apply (div_le_div_iff₀ (pow_pos hp _) (mul_pos (pow_pos hc' _) hs)).mpr
    simp only [one_mul]
    calc
      _ = (c^2)^n*s^2 := by ring
      _ ≤ _ := hh

theorem invPole_recur {c : ℝ} (hc : 0<c) (n : ℕ) :
    (∫ s,invPole c (n+2) s ∂half)=
      (2*(n:ℝ)+1)/(2*((n:ℝ)+1)*c^2)*(∫ s,invPole c (n+1) s ∂half) := by
  let A := 2*((n:ℝ)+1)*c^2
  let B := 2*(n:ℝ)+1
  let f (s : ℝ) := s/(pole c s)^(n+1)
  let d (s : ℝ) := A*invPole c (n+2) s-B*invPole c (n+1) s
  have hd (s : ℝ) (_ : s∈Ici (0:ℝ)) : HasDerivAt f (d s) s := by
    have hp : HasDerivAt (pole c) (2*s) s := by
      unfold pole
      simpa using ((hasDerivAt_id s).pow 2).add_const (c^2)
    have hpow := hp.pow (n+1)
    have h := (hasDerivAt_id s).div hpow (pow_ne_zero _ (pole_pos hc s).ne')
    simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one,id_eq,one_mul] at h
    have he : ((pole c s)^(n+1)-s*(((n:ℝ)+1)*(pole c s)^n*(2*s))) /
        ((pole c s)^(n+1))^2=d s := by
      unfold d A B invPole
      have hbase : (pole c s)^n≠0 := pow_ne_zero _ (pole_pos hc s).ne'
      rw [show n+2=(n+1)+1 by omega, pow_succ (pole c s) (n+1),pow_succ (pole c s) n]
      field_simp [hbase,(pole_pos hc s).ne']
      unfold pole
      ring
    change HasDerivAt f (((pole c s)^(n+1)-s*(((n:ℝ)+1)*(pole c s)^n*(2*s))) / (((pole c s)^(n+1))^2)) s at h
    rw [he] at h
    exact h
  have hi : Integrable d half :=
    ((invPole_integrable hc (n+1)).const_mul A).sub ((invPole_integrable hc n).const_mul B)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi (oddPole_tendsto hc n)
  change (∫ s,d s ∂half)=0-f 0 at he
  have h0 : f 0=0 := by unfold f; exact zero_div _
  rw [h0,sub_zero] at he
  unfold d at he
  rw [integral_sub ((invPole_integrable hc (n+1)).const_mul A)
    ((invPole_integrable hc n).const_mul B),integral_const_mul,integral_const_mul] at he
  have hA : 0<A := by unfold A; positivity
  change (∫ s,invPole c (n+2) s ∂half)=B/A*(∫ s,invPole c (n+1) s ∂half)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hA.ne').mpr
  linarith only [he]

theorem mixPole_integrable {a c : ℝ} (ha : 0<a) (hc : 0<c) (n : ℕ) :
    Integrable (mixPole a c (n+1)) half := by
  refine (invPole_integrable hc n).mono'
    ((measurable_id.pow_const 2).div (((measurable_id.pow_const 2).add measurable_const).mul
      (((measurable_id.pow_const 2).add measurable_const).pow_const _))).aestronglyMeasurable
    (Eventually.of_forall fun s=>?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by
    unfold mixPole
    exact div_nonneg (sq_nonneg _) (mul_nonneg (pole_pos ha _).le (pow_nonneg (pole_pos hc _).le _)))]
  unfold mixPole invPole
  apply (div_le_div_iff₀ (mul_pos (pole_pos ha s) (pow_pos (pole_pos hc s) _))
    (pow_pos (pole_pos hc s) _)).mpr
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by unfold pole; linarith only [sq_nonneg a])
    (pow_nonneg (pole_pos hc s).le _)

/-- Partial fractions for distinct a,c. The certified range in the
canonical threshold argument ensures strict a>c>b>0. -/
theorem mixPole_one {a c : ℝ} (ha : 0<a) (hc : 0<c) (hac : a≠c) :
    (∫ s,mixPole a c 1 s ∂half)=Real.pi/(2*(a+c)) := by
  have he (s : ℝ) : mixPole a c 1 s=
      (a^2*invPole a 1 s-c^2*invPole c 1 s)/(a^2-c^2) := by
    have hne : a^2-c^2≠0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (add_pos ha hc).ne' (sub_ne_zero.mpr hac)
    unfold mixPole invPole
    rw [pow_one]
    field_simp [hne,(pole_pos ha s).ne',(pole_pos hc s).ne']
    unfold pole
    ring
  simp_rw [he]
  rw [integral_div,integral_sub ((invPole_single ha).1.const_mul (a^2))
    ((invPole_single hc).1.const_mul (c^2)),integral_const_mul,integral_const_mul,
    (invPole_single ha).2,(invPole_single hc).2]
  have hne : a^2-c^2≠0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (add_pos ha hc).ne' (sub_ne_zero.mpr hac)
  field_simp [hne,ha.ne',hc.ne',(add_pos ha hc).ne']
  ring

theorem mixPole_recur {a c : ℝ} (ha : 0<a) (hc : 0<c) (n : ℕ) :
    (a^2-c^2)*(∫ s,mixPole a c (n+2) s ∂half)=
      (∫ s,invPole c (n+1) s ∂half)-c^2*(∫ s,invPole c (n+2) s ∂half)-
        ∫ s,mixPole a c (n+1) s ∂half := by
  have he (s : ℝ) : (a^2-c^2)*mixPole a c (n+2) s=
      invPole c (n+1) s-c^2*invPole c (n+2) s-mixPole a c (n+1) s := by
    unfold mixPole invPole
    rw [show n+2=(n+1)+1 by omega,pow_succ (pole c s) (n+1)]
    field_simp [(pole_pos ha s).ne',(pole_pos hc s).ne',pow_ne_zero _ (pole_pos hc s).ne']
    unfold pole
    ring
  rw [←integral_const_mul]
  simp_rw [he]
  have h₀ : Integrable (invPole c (n+1)) half := invPole_integrable hc n
  have h₂ : Integrable (invPole c (n+2)) half := invPole_integrable hc (n+1)
  have h₁ : Integrable (fun s=>invPole c (n+1) s-c^2*invPole c (n+2) s) half :=
    h₀.sub (h₂.const_mul _)
  have h₃ : Integrable (mixPole a c (n+1)) half := mixPole_integrable ha hc n
  rw [integral_sub h₁ h₃,integral_sub h₀ (h₂.const_mul (c^2)),integral_const_mul]

end SKCold.Deficit
end
#print axioms SKCold.Deficit.invPole_recur
#print axioms SKCold.Deficit.mixPole_one
#print axioms SKCold.Deficit.mixPole_recur
