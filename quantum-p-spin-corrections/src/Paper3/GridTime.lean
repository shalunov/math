module

public import Paper3.Tangent
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Thermo
open Interp
variable {n p : ℕ} {L Γ : ℝ}

abbrev Box (k : ℕ) := Fin (k*k+1)
abbrev Mesh (k : ℕ) := Box k × Box k
def clip (k j : ℕ) : Box k := ⟨min j (k*k),Nat.lt_succ_of_le (min_le_right _ _)⟩
def idx (k : ℕ) (x : ℝ) := clip k ⌊x*k⌋₊
def grid (k : ℕ) (z : Time) : Mesh k := (idx k z.1,idx k z.2)
def rt (k : ℕ) (i : Box k) := ((i.val:ℝ)+1)/k
def locate (k : ℕ) (i : Mesh k) : Time := (rt k i.1,rt k i.2)
def sample (k : ℕ) := locate k ∘ grid k

theorem grid_meas (k : ℕ) : Measurable (grid k) := by
  have hm : Measurable (idx k) := (measurable_of_countable (clip k)).comp
    ((Nat.floor_mono (R:=ℝ)).measurable.comp (measurable_id.mul_const (k:ℝ)))
  exact (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
theorem sample_meas (k : ℕ) : Measurable (sample k) :=
  (measurable_of_countable _).comp (grid_meas k)

theorem approach {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ k : ℕ in atTop, x ≤ rt k (idx k x) ∧ rt k (idx k x) ≤ x + 1/(k:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop x)] with k hk h
  have hm : ⌊x*k⌋₊ ≤ k*k := by
    have hh : x*k ≤ ((k*k:ℕ):ℝ) := by push_cast; exact mul_le_mul_of_nonneg_right h (by positivity)
    simpa only [Nat.floor_natCast] using Nat.floor_mono hh
  have hp : (0:ℝ)<k := by positivity
  simp only [rt,idx,clip,min_eq_left hm]
  constructor
  · exact (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le
  · rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    exact add_le_add_left (Nat.floor_le (mul_nonneg hx hp.le)) _

theorem sampled_value (w : Loop) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ k : ℕ in atTop, value w (rt k (idx k x)) = value w x := by
  have step (v : ℝ) : ∀ᶠ k : ℕ in atTop, (v ≤ rt k (idx k x) ↔ v ≤ x) := by
    by_cases hv : v ≤ x
    · exact (approach hx).mono fun k h => iff_of_true (hv.trans h.1) hv
    have h0 := sub_pos.mpr (lt_of_not_ge hv)
    have ht : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [approach hx,ht.eventually_lt_const h0] with k h hh
    exact iff_of_false (not_le.mpr (by linarith [h.2])) hv
  have hh := (eventually_all_finset (range (2*w.2.1))
    (p:=fun i k => w.2.2 i ≤ rt k (idx k x) ↔ w.2.2 i ≤ x)).mpr fun i _ => step (w.2.2 i)
  filter_upwards [hh] with k hk
  have he : (∑ j ∈ range (2*w.2.1), if w.2.2 j ≤ rt k (idx k x) then 1 else 0 : ℕ) =
      ∑ j ∈ range (2*w.2.1), if w.2.2 j ≤ x then 1 else 0 := by
    apply sum_congr rfl
    intro j hj
    simp only [hk j hj]
  unfold value
  rw [he]

def err (k : ℕ) (w : Loop) (z : Time) := |pair w z - pair w (sample k z)|
def loss (L : ℝ) (k : ℕ) := site L (err k)

theorem err_bd (k : ℕ) (w : Loop) (z : Time) : |err k w z| ≤ 2 := by
  rw [err,abs_abs]
  exact (abs_sub _ _).trans_eq (by rw [pair_abs,pair_abs]; norm_num)
theorem err_joint (k : ℕ) : Joint (err k) :=
  B.of_bound (pair_meas.sub (pair_meas.comp (f := fun z : Loop × Time => (z.1, sample k z.2))
    (measurable_fst.prodMk ((sample_meas k).comp measurable_snd)))).norm fun _ => err_bd _ _ _
theorem loss_bd (L : ℝ) (k : ℕ) (w : Loop) :
    |loss L k w| ≤ 2 * (area L).real Set.univ := by
  simpa only [loss,site,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ:=area L) (f:=err k w) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact err_bd _ _ _)

theorem loss_zero (L : ℝ) (w : Loop) : Tendsto (fun k => loss L k w) atTop (𝓝 0) := by
  have ha : ∀ᵐ z ∂area L, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd))).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact ⟨hx.1,hy.1⟩
  have hm (k : ℕ) : Measurable (err k w) :=
    (B.meas (err_joint k)).comp (f := fun z : Time => (w, z)) (measurable_const.prodMk measurable_id)
  have hh : ∀ᵐ z ∂area L, Tendsto (fun k => err k w z) atTop (𝓝 ((fun _ => (0:ℝ)) z)) := by
    filter_upwards [ha] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [sampled_value w hz.1,sampled_value w hz.2] with k h₁ h₂
    simp [err,pair,sample,grid,locate,h₁,h₂]
  have h := tendsto_integral_of_dominated_convergence (μ:=area L) (F:=fun k => err k w)
    (f:=fun _ => 0) (fun _ => 2) (fun k => (hm k).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact err_bd _ _ _) hh
  simpa only [integral_zero,loss,site] using h
end Paper3.Thermo
