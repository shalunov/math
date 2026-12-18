module

public import Paper3.Profiles
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Thermo
open Interp
variable {n p : ℕ} {L Γ : ℝ}
def site (L : ℝ) (f : Loop → Time → ℝ) (w : Loop) := ∫ z, f w z ∂area L
def Joint (f : Loop → Time → ℝ) := B (fun x : Loop × Time => f x.1 x.2)
variable {f : Loop → Time → ℝ}

theorem site_B (L : ℝ) (hf : Joint f) : B (site L f) := by
  obtain ⟨k,_,hk⟩ := B.bd hf
  refine B.of_bound (B.meas hf).stronglyMeasurable.integral_prod_right'.measurable
    (c:=k*(area L).real Set.univ) fun w => ?_
  simpa only [site,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ:=area L) (f:=f w) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hk (w,z))

theorem sum_int (L : ℝ) (hf : Joint f) (w : Paths n) :
    Integrable (fun z => ∑ i, f (w i) z) (area L) := by
  obtain ⟨k,_,hk⟩ := B.bd hf
  apply integrable_finsetSum
  intro i _
  have h : B (f (w i)) := B.of_bound
    ((B.meas hf).comp (measurable_const.prodMk measurable_id)) (fun z => hk (w i,z))
  exact h.int _

theorem total_site (L : ℝ) (hf : Joint f) (w : Paths n) :
    total (site L f) w = ∫ z, ∑ i, f (w i) z ∂area L := by
  have hb (x : Loop) : B (f x) := by
    obtain ⟨k,_,hk⟩ := B.bd hf
    exact B.of_bound ((B.meas hf).comp (measurable_const.prodMk measurable_id)) fun z => hk (x,z)
  rw [integral_finsetSum _ fun i _ => (hb (w i)).int _]; rfl

def UnitProfile (y : Time → ℝ) := Measurable y ∧ ∀ z, |y z| ≤ 1
variable {y : Time → ℝ}
def localLine (p : ℕ) (y : Time → ℝ) (w : Loop) (z : Time) := line p (y z) (pair w z)/4
def tangent (p : ℕ) (L : ℝ) (y : Time → ℝ) := site L (localLine p y)

theorem joint_line (p : ℕ) (hy : UnitProfile y) : Joint (localLine p y) := by
  have hy' : B (fun x : Loop × Time => y x.2) :=
    B.of_bound (hy.1.comp measurable_snd) fun z => hy.2 _
  have hv : B (fun x : Loop × Time => pair x.1 x.2) :=
    B.of_bound pair_meas fun z => (pair_abs _ _).le
  have hp (k : ℕ) : B (fun x : Loop × Time => (y x.2)^k) := by
    apply B.of_bound (hy'.meas.pow_const k) (c:=1)
    intro z; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy.2 _)
  have h := ((hp p).sub (((hp (p-1)).cm (p:ℝ) |>.mul (hv.sub hy')).cm (-1))).mul (B.const (4:ℝ)⁻¹)
  simpa only [Joint,localLine,line,div_eq_mul_inv,neg_one_mul,sub_neg_eq_add] using h

theorem line_sum (p : ℕ) (y : Time → ℝ) (hn : 0 < n) (w : Paths n) (z : Time) :
    ∑ i, localLine p y (w i) z = n/4 * line p (y z) (q w z) := by
  unfold localLine line q total
  rw [← sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem tangent_minor (he : Even p) (L : ℝ) (hy : UnitProfile y) :
    Minor p L (tangent p L y) := by
  intro n hn w
  rw [tangent,total_site _ (joint_line p hy),cov_integral,← integral_const_mul]
  have hi : Integrable (fun z => ∑ i, localLine p y (w i) z) (area L) := by
    obtain ⟨_,_,hk⟩ := B.bd (joint_line p hy)
    apply integrable_finsetSum
    intro i _
    have h : B (localLine p y (w i)) :=
      B.of_bound ((B.meas (joint_line p hy)).comp (measurable_const.prodMk measurable_id))
        (fun z => hk (w i,z))
    exact h.int _
  apply integral_mono hi (((q_power w p).int _).const_mul _)
  intro z
  dsimp only
  rw [line_sum p y hn]
  exact mul_le_mul_of_nonneg_left (support he _ _) (by positivity)
end Paper3.Thermo
