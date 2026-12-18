module

public import Paper3.Paley
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
def peak (g : Couplings n p) := univ.sup' univ_nonempty (U g)
def maximum (n p : ℕ) := (∫ g, peak g ∂disorder n p)/n

theorem peak_point (g : Couplings n p) : ∃ x, peak g = U g x := by
  obtain ⟨x,_,h⟩ := exists_mem_eq_sup' univ_nonempty (U g)
  exact ⟨x,h⟩
theorem below (g : Couplings n p) (x : Spin n) : U g x ≤ peak g :=
  le_sup' (U g) (mem_univ x)

theorem peak_meas (n p : ℕ) : Measurable (peak (n:=n) (p:=p)) := by
  have h := Finset.measurable_sup' univ_nonempty (f:=fun (x : Spin n) (g : Couplings n p) => U g x)
    (fun x _ => ((continuous_apply x).comp continuous_U).measurable)
  simpa only [show univ.sup' univ_nonempty (fun (x : Spin n) (g : Couplings n p) => U g x) =
      peak by funext g; rw [Finset.sup'_apply]; rfl] using h

theorem peak_int (n p : ℕ) : Integrable peak (disorder n p) := by
  apply (integrable_finsetSum univ (fun x _ => (U_integrable x).norm)).mono'
    (peak_meas n p).aestronglyMeasurable
  apply ae_of_all
  intro g
  obtain ⟨x,h⟩ := peak_point g
  rw [h]
  exact single_le_sum (fun y _ => norm_nonneg (U g y)) (mem_univ _)

theorem peak_coord (n p : ℕ) : Conc.coord (peak (n:=n) (p:=p)) (radial n p) := by
  intro w g u v
  have hh (b c : ℝ) : peak (Function.update g w b)-peak (Function.update g w c) ≤
      |radial n p*(b-c)| := by
    obtain ⟨x,hx⟩ := peak_point (Function.update g w b)
    rw [hx,← single_change w g b c x]
    exact (sub_le_sub_left (below _ x) _).trans (le_abs_self _)
  have h := hh v u
  rw [abs_mul,abs_sub_comm v u,← abs_mul] at h
  exact abs_le.mpr ⟨by dsimp; linarith,hh u v⟩

theorem peak_upper (hn : 0 < n) (p : ℕ) : maximum n p ≤ a := by
  have h₁ := ((peak_int n p).sub (integrable_const (n*a))).const_mul (2*a)
  have h₂ := integrable_finsetSum univ (fun x _ => density_int hn p x a)
  have hh := integral_mono (h₁.add (integrable_const 1)) (h₂.div_const (2^n)) (by
    intro g
    simp only [Pi.add_apply,Pi.sub_apply]
    obtain ⟨x,hx⟩ := peak_point g
    rw [hx]
    refine (Real.add_one_le_exp _).trans ?_
    have h : density a x g ≤ ∑ y, density a y g :=
      single_le_sum (f:=fun y => density a y g) (fun y _ => (Real.exp_pos _).le) (mem_univ _)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by positivity))
    unfold density
    rw [show (2:ℝ)^n = Real.exp (n*a^2) by rw [a_sq,Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ)<2)],← Real.exp_sub]
    congr 1; ring)
  have hi : Integrable (fun g => 2*a*(peak g-n*a)) (disorder n p) := h₁
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_sub (peak_int n p)
    (integrable_const _),integral_div,integral_finsetSum _ (fun x _ => density_int hn p x a)] at hh
  simp only [integral_const,probReal_univ,one_smul,density_mean hn,sum_const,card_univ,card_spin,
    nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity : (2:ℝ)^n≠0)] at hh
  rw [maximum,div_le_iff₀ (by positivity : (0:ℝ)<n)]
  apply le_of_mul_le_mul_left _ a_pos
  linarith
end Paper3.High
