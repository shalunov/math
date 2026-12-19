module
public import Dominance
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

def ringSet : Set ℂ := closedBall (0:ℂ) 2 ∩ {w | 1 ≤ ‖w‖}

theorem ring_compact : IsCompact ringSet :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem ring_ne {w : ℂ} (hw : w ∈ ringSet) : w ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le hw.2)

theorem uniform_ring {P : Scale → Prop} (h : ∀ w ∈ ringSet, ∀ᶠ x in toward w, P x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w ∈ ringSet, P (r,w) := by
  obtain ⟨U,hU,B,hB,hb⟩ := Filter.mem_prod_iff.mp
    (ring_compact.mem_prod_nhdsSet_of_forall (l := 𝓝[>] (0 : ℝ)) (s := {x | P x}) h)
  filter_upwards [hU] with r hr
  exact fun _ hw => hb ⟨hr,subset_of_mem_nhdsSet hB hw⟩

namespace EndData
variable {ι : Type} [Fintype ι] [Nonempty ι] (E : EndData ι)

def boundAt (M r : ℝ) := Real.log (Fintype.card ι) + M/r^E.d

theorem uniform_growth :
    ∃ M, 0 < M ∧ (∀ w ∈ ringSet, |envelope E.d E.a w| ≤ M) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w ∈ ringSet,
        ‖E.g (atEnd (r,w))‖ ≤ Real.exp (E.boundAt M r) := by
  obtain ⟨B,hB⟩ := ring_compact.exists_bound_of_continuousOn (env_cont E.d E.a).continuousOn
  let M := |B|+1
  have ha (w : ℂ) (hw : w ∈ ringSet) : |envelope E.d E.a w| < M := by
    have h := hB w hw
    rw [Real.norm_eq_abs] at h
    exact lt_of_le_of_lt (h.trans (le_abs_self _)) (lt_add_one _)
  refine ⟨M,by unfold M; positivity,fun w hw => (ha w hw).le,?_⟩
  apply uniform_ring (P := fun x => ‖E.g (atEnd x)‖ ≤ Real.exp (E.boundAt M x.1))
  intro w hw
  have hs : ∀ᶠ x in toward w, ∀ i, ‖E.f i (atEnd x)‖ ≤ Real.exp (M/x.1^E.d) := by
    rw [eventually_all]
    intro i
    have hh := (env_ge E.d E.a w i).trans_lt ((le_abs_self _).trans_lt (ha w hw))
    filter_upwards [(E.rate_limit (ring_ne hw) i).eventually_lt_const hh,
      scale_pos w,E.nonzero (ring_ne hw) i] with x hx hr hv
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hv)).mp
      ((le_div_iff₀ (pow_pos hr E.d)).mpr ((mul_comm ..).le.trans hx.le))
  filter_upwards [hs] with x hx
  change ‖E.g (atEnd (x.1,x.2))‖ ≤ Real.exp (E.boundAt M x.1)
  simp only [g,exponentialSum,Finset.sum_apply,boundAt,Real.exp_add,Real.exp_log
    (by positivity : 0 < (Fintype.card ι : ℝ))]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)).trans
    (by simp))

theorem uniform_order :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w ∈ ringSet,
      AnalyticAt ℂ E.g (atEnd (r,w)) ∧
      analyticOrderAt E.g (atEnd (r,w)) ≤ Fintype.card ι := by
  have hd := sum_regular Finset.univ (fun i _ => (E.coeff i).1) (fun i _ => E.phase i)
  have hm := multiplicity Finset.univ E.b E.p Finset.univ_nonempty (fun i _ => E.coeff i)
    (fun i _ => E.phase i) (fun i _ j _ => E.sep i j)
  apply uniform_ring (P := fun x => AnalyticAt ℂ E.g (atEnd x) ∧ analyticOrderAt E.g (atEnd x) ≤ Fintype.card ι)
  intro w hw
  filter_upwards [(approach (ring_ne hw)).eventually (hd.and hm)] with x hx
  exact ⟨hx.1,hx.2.le⟩
end EndData

def shift (w z : ℂ) := w + z/16
def chart (w : ℂ) (r : ℝ) (z : ℂ) := atEnd (r,shift w z)

variable {w z : ℂ} {r : ℝ}

theorem shift_band (hl : 5/4 < ‖w‖) (hu : ‖w‖ < 7/4) (hz : ‖z‖ < 3) :
    1 < ‖shift w z‖ ∧ ‖shift w z‖ < 2 := by
  have he : ‖z/(16:ℂ)‖ = ‖z‖/16 := by rw [norm_div]; norm_num
  have h := norm_sub_norm_le w (-(z/16))
  rw [norm_neg,sub_neg_eq_add] at h
  unfold shift
  constructor <;> linarith [norm_add_le w (z/16)]

theorem shift_mem (hl : 5/4 < ‖w‖) (hu : ‖w‖ < 7/4) (hz : ‖z‖ < 3) :
    shift w z ∈ ringSet :=
  ⟨mem_closedBall_zero_iff.mpr (shift_band hl hu hz).2.le,(shift_band hl hu hz).1.le⟩

theorem chart_reg (hr : 0 < r) (h : shift w z ≠ 0) :
    AnalyticAt ℂ (chart w r) z ∧ deriv (chart w r) z ≠ 0 := by
  have hs : AnalyticAt ℂ (shift w) z := by unfold shift; fun_prop
  refine ⟨?_,?_⟩
  · change AnalyticAt ℂ ((fun _ => (r:ℂ)) / shift w) z
    exact analyticAt_const.div hs h
  have hd : HasDerivAt (shift w) (1/16) z :=
    ((hasDerivAt_id' z).div_const (16:ℂ)).const_add w
  have he := (hasDerivAt_const z (r:ℂ)).div hd h
  change deriv ((fun _ => (r:ℂ)) / shift w) z ≠ 0
  rw [he.deriv,zero_mul,zero_sub]
  exact div_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (by norm_num))) (pow_ne_zero _ h)

theorem chart_inj (hr : 0 < r) (w : ℂ) : Function.Injective (chart w r) := by
  intro x y h
  have he : shift w x = shift w y := by
    change (r:ℂ) / shift w x = (r:ℂ) / shift w y at h
    rw [div_eq_mul_inv,div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h)
  unfold shift at he
  exact (div_left_inj' (by norm_num : (16:ℂ) ≠ 0)).mp (add_left_cancel he)

theorem chart_annulus (hl : 5/4 < ‖w‖) (hu : ‖w‖ < 7/4) (hr : 0 < r) (hz : ‖z‖ < 3) :
    r/2 < ‖chart w r z‖ ∧ ‖chart w r z‖ < r := by
  obtain ⟨h₁,h₂⟩ := shift_band hl hu hz
  rw [chart,atEnd,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact ⟨div_lt_div_of_pos_left hr (one_pos.trans h₁) h₂,div_lt_self hr h₁⟩
end EAC.ResultI
end
