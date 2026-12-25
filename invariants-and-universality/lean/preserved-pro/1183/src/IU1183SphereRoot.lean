module
public import IU1183SpherePath
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped lp ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
set_option maxHeartbeats 1200000
universe u
variable {I : Type u} (e : ℕ ↪ I)

theorem lower (y : ℓ²(I,ℝ)) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ gauge e (y + path e t) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ‖y‖
  let d := (n:ℝ)+1
  have hd : 1 ≤ d := by unfold d; simp
  let t := 1/(3 * d^2)
  have ht : 0 < t := by unfold t d; positivity
  have he : 3*d^2*t = 1 := by unfold t; field_simp
  refine ⟨t,(by exact ht),?_,le_trans ?_ (le_gauge e _ (e n))⟩
  · have hd' : 1 ≤ 3*d^2 := by nlinarith
    exact div_le_self zero_le_one hd'
  rw [le_div_iff₀ (wt_pos e _),wt,length_nat,lp.coeFn_add,Pi.add_apply,path_eval e ht]
  refine le_trans ?_ (le_abs_self _)
  have hy : |y (e n)| ≤ ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm (by norm_num) y _
  have hy' : -(y (e n)) ≤ ‖y‖ := (neg_le_abs _).trans hy
  have ha : d - d^2*t ≤ amp n t := le_max_left _ _
  change t * (2 * d ^ 2) ≤ _
  have hn' : ‖y‖ + 1 < d := by unfold d; linarith
  nlinarith only [he,hy',ha,hn']

theorem solve (y : ℓ²(I,ℝ)) : ∃ t, 0 < t ∧ gauge e (y + path e t) = t := by
  obtain ⟨s,hs,h1,hg⟩ := lower e y
  let r := gauge e y + 1
  have hr : 1 ≤ r := le_add_of_nonneg_left (gauge_nonneg e y)
  let f (t : ℝ) := gauge e (y + path e t) - t
  have hc : ContinuousOn f (Icc s r) := by
    intro t ht
    exact (((cont_gauge e).continuousAt.comp
      (continuousAt_const.add (path_cont e (hs.trans_le ht.1)))).sub
      continuousAt_id).continuousWithinAt
  have hh : 0 ∈ Icc (f r) (f s) := by
    refine ⟨?_,sub_nonneg.mpr hg⟩
    unfold f
    rw [path_cut e hr,add_zero]
    unfold r
    linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (h1.trans hr) hc hh
  exact ⟨t,hs.trans_le ht.1,sub_eq_zero.mp he⟩

theorem sol_bound {x y : ℓ²(I,ℝ)} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx : gauge e (x + path e s) = s) (hy : gauge e (y + path e t) = t) :
    s ≤ t + 2 * dist x y := by
  by_cases h : s ≤ t
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hv := path_bound e x hs ht
  rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)),hx] at hv
  have hw := gauge_dist e (x + path e t) (y + path e t)
  rw [dist_add_right,hy] at hw
  linarith

def root (x : ℓ²(I,ℝ)) := (solve e x).choose
theorem root_pos (x : ℓ²(I,ℝ)) : 0 < root e x := (solve e x).choose_spec.1
theorem root_eq (x : ℓ²(I,ℝ)) : gauge e (x + path e (root e x)) = root e x :=
  (solve e x).choose_spec.2
theorem root_uniq (x : ℓ²(I,ℝ)) {t : ℝ} (ht : 0 < t) (h : gauge e (x + path e t) = t) :
    root e x = t := by
  have h1 := sol_bound e (root_pos e x) ht (root_eq e x) h
  have h2 := sol_bound e ht (root_pos e x) h (root_eq e x)
  rw [dist_self] at h1 h2
  linarith

theorem root_cont : Continuous (root e) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨ε/2,half_pos hε,fun y hy => ?_⟩
  have h1 := sol_bound e (root_pos e x) (root_pos e y) (root_eq e x) (root_eq e y)
  have h2 := sol_bound e (root_pos e y) (root_pos e x) (root_eq e y) (root_eq e x)
  rw [dist_comm x y] at h1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

def del (x : ℓ²(I,ℝ)) := x + path e (root e x)
def fill (x : ℓ²(I,ℝ)) := x - path e (gauge e x)
theorem del_ne (x : ℓ²(I,ℝ)) : del e x ≠ 0 := by
  intro h
  have g := root_eq e x
  unfold del at h
  rw [h,gauge_zero] at g
  exact (root_pos e x).ne g

theorem del_cont : Continuous (del e) := by
  refine continuous_id.add (continuous_iff_continuousAt.mpr (fun x => ?_))
  exact (path_cont e (root_pos e x)).comp (root_cont e).continuousAt

theorem fill_cont {x : ℓ²(I,ℝ)} (hx : x ≠ 0) : ContinuousAt (fill e) x :=
  continuousAt_id.sub ((path_cont e (gauge_pos e hx)).comp (cont_gauge e).continuousAt)

theorem fill_del (x : ℓ²(I,ℝ)) : fill e (del e x) = x := by
  unfold fill del
  rw [root_eq,add_sub_cancel_right]

theorem del_fill {x : ℓ²(I,ℝ)} (hx : x ≠ 0) : del e (fill e x) = x := by
  unfold del fill
  rw [root_uniq e _ (gauge_pos e hx) (by rw [sub_add_cancel]),sub_add_cancel]

theorem fixed {x : ℓ²(I,ℝ)} (hx : 1 ≤ gauge e x) : del e x = x ∧ fill e x = x := by
  have h : fill e x = x := by unfold fill; rw [path_cut e hx,sub_zero]
  refine ⟨?_,h⟩
  have hx' : x ≠ 0 := by
    rintro rfl
    rw [gauge_zero] at hx
    norm_num at hx
  have hi := del_fill e hx'
  rwa [h] at hi

#print axioms solve
#print axioms del_cont
#print axioms fill_cont
#print axioms del_fill
#print axioms fill_del
#print axioms fixed
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
end
