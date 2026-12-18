module

public import Paper3.Maximum
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
variable {L b : ℝ}
def centered (F : Couplings n p → ℝ) (L : ℝ) : Prop :=
  ∀ s : ℝ, let A := ∫ g, F g ∂disorder n p
           let G := fun g => Real.exp (s * (F g - A))
           Integrable G (disorder n p) ∧
           (∫ g, G g ∂disorder n p) ≤ Real.exp (n*s^2*L^2/2)

theorem peak_centered (hn : 0 < n) (p : ℕ) : centered (peak (n:=n) (p:=p)) 1 := by
  intro s
  have h := Conc.centered (peak_meas n p) (peak_int n p) (peak_coord n p) s
  have he : (Fintype.card (Word n p) : ℝ) * (s*radial n p)^2 = n*s^2*(1:ℝ)^2/2 := by
    rw [mul_pow,radial,Real.sq_sqrt (by positivity)]
    simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    field_simp
  rw [he] at h
  exact h

theorem static_centered (hn : 0 < n) (p : ℕ) (hL : 0 ≤ L) :
    centered (fun g : Couplings n p => Real.log (Z L 0 g)) L := by
  have := Thermo.bare_fin hL (le_refl 0)
  have he : (fun g : Couplings n p => Real.log (Z L 0 g)) =
      logTrace (Interp.law (bare L 0) n) L := by
    funext g; rw [feynman_kac _ hL (le_refl 0)]; rfl
  rw [he]
  exact restricted_mgf _ (Interp.law_pos _ (Thermo.bare_pos hL (le_refl 0)) n) hn p hL

theorem centered.markov {F : Couplings n p → ℝ} (hf : centered F L)
    (he : ∀ g ∈ many n p t, n*b ≤ F g) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (s*(n*b - ∫ g, F g ∂disorder n p)) * chance n p t ≤
      Real.exp (n*s^2*L^2/2) := by
  obtain ⟨hi,h⟩ := hf s
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun _ => (Real.exp_pos _).le)) hi (Real.exp (s*(n*b - ∫ g, F g ∂disorder n p)))).trans h)
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun g hg =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub (he g hg) le_rfl) hs)) (Real.exp_pos _).le

theorem Guard.transfer (hg : Guard p t 0) (ht : 0 ≤ t)
    (F : ∀ n, Couplings n p → ℝ) (hf : ∀ n, 0 < n → centered (F n) L)
    (he : ∀ u : ℝ, 0 < u → ∀ᶠ n : ℕ in atTop, ∀ g ∈ many n p t, n*(b-u) ≤ F n g)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (∫ g, F n g ∂disorder n p)/n)) :
    b ≤ liminf (fun n : ℕ => (∫ g, F n g ∂disorder n p)/n) atTop := by
  apply le_of_forall_pos_le_add
  intro u hu
  rw [← sub_le_iff_le_add]
  let s := u/(1+L^2)
  have hs : 0 < s := by unfold s; positivity
  have hl : s*L^2 ≤ u := by
    unfold s
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  let d := s*u/4
  have hd : 0 < d := by unfold d; positivity
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [eventually_gt_atTop 0,hg.chance_lower ht hd,he (u/4) (by positivity)]
    with n hn hc h
  have hh := (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans
    ((hf n hn).markov h hs.le)
  rw [← Real.exp_add,Real.exp_le_exp,zero_add] at hh
  rw [le_div_iff₀ (by positivity : (0:ℝ)<n)]
  apply le_of_mul_le_mul_left _ hs
  unfold d at hh
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ n*s by positivity)]
end Paper3.High
