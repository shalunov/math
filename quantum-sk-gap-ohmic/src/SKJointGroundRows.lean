module
public import SKJointGroundPSD
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Filter Topology
namespace SKJointKMS

/-- Mixed ground-state Stieltjes transition in the physical energy
coordinates: oscillator positions, not creation/annihilation coordinates. -/
def groundCrossTerm (w q b : ℝ) (z : ℂ) : ℂ :=
  ((2*w*q*b : ℝ):ℂ) / (((w^2 : ℝ):ℂ)+z)

def energyCrossMass (w q b : ℝ) : ℂ := ((2*w*q*b : ℝ):ℂ)

/-- The exact spectral row identity on one transition of the same
Hamiltonian. The plus sign in the response denominator and the separate
double-commutator term are both essential. -/
theorem groundCrossTerm_row (w Ω c q s b : ℝ) (z : ℂ)
    (hDen : (((w^2 : ℝ):ℂ)+z)≠0)
    (hEOM : (Ω^2-w^2)*q=c*s) :
    (((Ω^2 : ℝ):ℂ)+z)*groundCrossTerm w q b z =
      (c:ℂ)*groundCrossTerm w s b z+energyCrossMass w q b := by
  have hc : (((Ω^2 : ℝ):ℂ)-((w^2 : ℝ):ℂ))*(q:ℂ)=(c:ℂ)*(s:ℂ) := by
    exact_mod_cast hEOM
  rw [groundCrossTerm,groundCrossTerm,energyCrossMass]
  field_simp [hDen]
  push_cast
  have hc' : ((Ω:ℂ)^2-(w:ℂ)^2)*(q:ℂ)=(c:ℂ)*(s:ℂ) := by
    simpa only [Complex.ofReal_pow] using hc
  linear_combination (2*(w:ℂ)*(b:ℂ))*hc'

theorem groundDen_ne_of_im_pos (w : ℝ) {z : ℂ} (hz : 0<z.im) :
    (((w^2 : ℝ):ℂ)+z) ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.zero_im] at hi
  exact hz.ne' hi

theorem groundCrossTerm_norm_bound {w : ℝ} (hw : 0≤w) (a b : ℝ)
    {z : ℂ} (hz : 0<z.im) :
    ‖groundCrossTerm w a b z‖≤(2*w*|a*b|)/z.im := by
  have hh : z.im≤‖(((w^2 : ℝ):ℂ)+z)‖ := by
    have h := Complex.abs_im_le_norm (((w^2 : ℝ):ℂ)+z)
    simpa only [Complex.add_im,Complex.ofReal_im,zero_add,abs_of_pos hz] using h
  rw [groundCrossTerm,norm_div,Complex.norm_real,Real.norm_eq_abs,mul_assoc,abs_mul,
    abs_of_nonneg (mul_nonneg (by norm_num) hw)]
  exact div_le_div_of_nonneg_left (by positivity) hz hh

variable {I : Type*}

def groundCross (w q b : I→ℝ) (z : ℂ) : ℂ :=
  ∑' i, groundCrossTerm (w i) (q i) (b i) z

theorem groundCross_summable (w q b : I→ℝ) (hw : ∀ i, 0≤w i)
    (h : Summable fun i=>w i*|q i*b i|) {z : ℂ} (hz : 0<z.im) :
    Summable (fun i=>groundCrossTerm (w i) (q i) (b i) z) := by
  have hp : Summable (fun i=>2*w i*|q i*b i|/z.im) := by
    simpa only [mul_assoc] using (h.mul_left 2).div_const z.im
  exact Summable.of_norm_bounded hp (fun i=>groundCrossTerm_norm_bound (hw i) (q i) (b i) hz)

theorem energyCrossMass_summable (w q b : I→ℝ) (hw : ∀ i, 0≤w i)
    (h : Summable fun i=>w i*|q i*b i|) :
    Summable fun i=>energyCrossMass (w i) (q i) (b i) := by
  apply Summable.of_norm
  have he (i : I) : ‖energyCrossMass (w i) (q i) (b i)‖=2*(w i*|q i*b i|) := by
    rw [energyCrossMass,Complex.norm_real,Real.norm_eq_abs,mul_assoc,abs_mul,
      abs_of_nonneg (mul_nonneg (by norm_num) (hw i)),mul_assoc]
  simp_rw [he]
  exact h.mul_left 2

/-- Article 2868–2873 after summing all actual inelastic transitions.
The raw total moment is the physical double-commutator input, not itself
assumed to be the response or a Stieltjes quotient. -/
theorem groundCross_row (w q s b : I→ℝ) (Ω c : ℝ) (hw : ∀ i, 0≤w i)
    (hqb : Summable fun i=>w i*|q i*b i|)
    (hsb : Summable fun i=>w i*|s i*b i|)
    (hEOM : ∀ i, (Ω^2-(w i)^2)*q i=c*s i) {z : ℂ} (hz : 0<z.im) :
    (((Ω^2 : ℝ):ℂ)+z)*groundCross w q b z =
      (c:ℂ)*groundCross w s b z + ∑' i, energyCrossMass (w i) (q i) (b i) := by
  have hs := groundCross_summable w s b hw hsb hz
  have hm := energyCrossMass_summable w q b hw hqb
  unfold groundCross
  rw [← tsum_mul_left,← tsum_mul_left,← (hs.mul_left (c:ℂ)).tsum_add hm]
  exact tsum_congr fun i=>groundCrossTerm_row (w i) Ω c (q i) (s i) (b i) z
    (groundDen_ne_of_im_pos _ hz) (hEOM i)

end SKJointKMS
end
end

#print axioms SKJointKMS.groundCrossTerm_row
#print axioms SKJointKMS.groundCross_summable
#print axioms SKJointKMS.groundCross_row
