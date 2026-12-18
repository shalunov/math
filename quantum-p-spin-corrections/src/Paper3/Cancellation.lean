module

public import Paper3.Coordinate
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace Paper3.Interp
variable {Ω ι : Type} [MeasurableSpace Ω]
variable [Fintype ι] {A : ι → Ω → ℝ}
variable (μ : Measure Ω) [IsFiniteMeasure μ]

def drift (A : ι → Ω → ℝ) (c d : ι → ℝ) (i : ι) (g : ι → ℝ) :=
  (d i*g i)*E μ (Y A c g) (A i) - (d i*c i)*E μ (Y A c g) (fun w => A i w*A i w)
def off (A : ι → Ω → ℝ) (c d : ι → ℝ) (i : ι) (g : ι → ℝ) :=
  d i*c i*(E μ (Y A c g) (A i)*E μ (Y A c g) (A i))

theorem slope_mean (hA : ∀ i, B (A i)) (c d g : ι → ℝ) :
    E μ (Y A c g) (slope A c d g) = ∑ i, drift μ A c d i g := by
  have h := Y_B hA c g
  unfold slope form
  rw [E_sum μ h (F:=fun i w => (d i*g i)*A i w - d i*c i*(A i w*A i w))
    (fun i => ((hA i).cm _).sub (((hA i).mul (hA i)).cm _))]
  apply sum_congr rfl
  intro i _
  rw [E_sub μ h ((hA i).cm _) (((hA i).mul (hA i)).cm _),E_cm,E_cm]
  rfl

theorem off_B (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) (c d : ι → ℝ) (i : ι) :
    B (off μ A c d i) := by
  have a := E_finite μ hm hA c (hA i)
  exact (a.mul a).cm _

theorem cancel (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) (c d : ι → ℝ) (i : ι) :
    Integrable (drift μ A c d i) (Conc.product ι) ∧
    (∫ g, drift μ A c d i g ∂Conc.product ι) = -(∫ g, off μ A c d i g ∂Conc.product ι) := by
  have a := E_finite μ hm hA c (hA i)
  obtain ⟨_,_,hk⟩ := a.bd
  have hj := Conc.coord_weight i a.meas hk
  have hv := (var_B μ hm hA c i).int (Conc.product ι)
  have ho := (off_B μ hm hA c d i).int (Conc.product ι)
  have he : drift μ A c d i = fun g =>
      d i*(g i*E μ (Y A c g) (A i) - varTerm μ A c i g) - off μ A c d i g := by
    funext g
    unfold drift varTerm off
    ring
  rw [he]
  have hi : Integrable (fun g => d i*(g i*E μ (Y A c g) (A i) - varTerm μ A c i g))
      (Conc.product ι) := (hj.sub hv).const_mul (d i)
  refine ⟨hi.sub ho,?_⟩
  rw [integral_sub hi ho,integral_const_mul,integral_sub hj hv,coordinate_ibp μ hm hA,
    sub_self,mul_zero,zero_sub]

theorem cancellation (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) (c d : ι → ℝ) :
    Integrable (fun g => E μ (Y A c g) (slope A c d g)) (Conc.product ι) ∧
    (∫ g, E μ (Y A c g) (slope A c d g) ∂Conc.product ι) =
      -(∫ g, ∑ i, off μ A c d i g ∂Conc.product ι) := by
  simp only [slope_mean μ hA]
  have h := cancel μ hm hA c d
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1,?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1,
    integral_finsetSum _ fun i _ => (off_B μ hm hA c d i).int _,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => (h i).2

theorem average_sign (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) {y : Ω → ℝ}
    (hy : B y) (a : ι → ℝ) (h : ∀ w, ∑ i, a i*A i w ≤ 0) :
    ∑ i, a i*E μ y (A i) ≤ 0 := by
  have b : ∀ i, B (fun w => a i*A i w) := fun i => (hA i).cm _
  have hh := E_mono μ hy (B.sum (F:=fun i w => a i*A i w) b) (B.const 0) h
  rw [E_sum μ hy (F:=fun i w => a i*A i w) b,E_const μ hm hy] at hh
  simpa only [E_cm] using hh

theorem off_sign (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) (c d : ι → ℝ)
    (h : ∀ w v, ∑ i, d i*c i*(A i w*A i v) ≤ 0) (g : ι → ℝ) :
    ∑ i, off μ A c d i g ≤ 0 := by
  have hy := Y_B hA c g
  have hh (w : Ω) := average_sign μ hm hA hy (fun i => d i*c i*A i w)
    (fun v => by simpa only [mul_assoc] using h w v)
  have he := average_sign μ hm hA hy (fun i => d i*c i*E μ (Y A c g) (A i))
    (fun w => by simpa only [mul_right_comm _ (A _ w)] using hh w)
  simpa only [off,mul_assoc] using he
end Paper3.Interp
