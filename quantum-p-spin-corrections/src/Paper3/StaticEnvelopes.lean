module

public import Paper3.HighVertices
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
variable {β Γ : ℝ}

theorem bracket (p : ℕ) (hβ : 0 < β) :
    lower β 0 p ≤ upper β 0 p ∧ upper β 0 p ≤ rem β := by
  obtain ⟨hu,hl⟩ := Thermo.pressure_bounds p hβ.le (le_refl 0)
  exact ⟨liminf_le_limsup hu hl,limsup_le_of_le hl.isCoboundedUnder_le
    ((eventually_gt_atTop 0).mono fun _ hn => pressure_static_upper hn p hβ)⟩

theorem field_lower (hg : Guard p t 0) (ht : 0 ≤ t) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    β*t-t^2 ≤ lower β Γ p := by
  apply (hg.static ht hβ).trans
  exact liminf_le_liminf (Eventually.of_forall fun n => pressure_static_lower n p hβ hΓ)
    (Thermo.pressure_bounds p hβ le_rfl).2 (Thermo.pressure_bounds p hβ hΓ).1.isCoboundedUnder_ge

theorem optimize (β : ℝ) : β * min a (β/2) - min a (β/2)^2 = rem β := by
  unfold rem
  split
  next h => rw [min_eq_right (by linarith : β/2 ≤ a)]; ring
  next h => rw [min_eq_left (by linarith : a ≤ β/2),a_sq]

theorem static_limits (hβ : 0 < β) :
    Tendsto (lower β 0) atTop (𝓝 (rem β)) ∧ Tendsto (upper β 0) atTop (𝓝 (rem β)) := by
  have h := edge_limit.min (tendsto_const_nhds (x:=β/2))
  have hl := (h.const_mul β).sub (h.pow 2)
  rw [optimize] at hl
  have hb : ∀ᶠ p in atTop, β * min (edge p) (β/2) - min (edge p) (β/2)^2 ≤ lower β 0 p := by
    filter_upwards [ready] with p hp
    have hn := (lt_min hp.close.1 (half_pos hβ)).le
    exact (hp.exact hn (min_le_left _ _)).static hn hβ.le
  have hu : ∀ᶠ p in atTop, upper β 0 p ≤ rem β := Eventually.of_forall fun p => (bracket p hβ).2
  have hm : ∀ᶠ p in atTop, lower β 0 p ≤ upper β 0 p := Eventually.of_forall fun p => (bracket p hβ).1
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds hb
    ((hm.and hu).mono fun _ hx => hx.1.trans hx.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      ((hb.and hm).mono fun _ hx => hx.1.trans hx.2) hu⟩

theorem physical_static_limits (hβ : 0 < β) :
    Tendsto (fun p => liminf (fun n => Distinct.pressure n p β 0) atTop) atTop (𝓝 (rem β)) ∧
    Tendsto (fun p => limsup (fun n => Distinct.pressure n p β 0) atTop) atTop (𝓝 (rem β)) := by
  simp_rw [(Distinct.envelopes _ hβ.le (le_refl 0)).1,(Distinct.envelopes _ hβ.le (le_refl 0)).2]
  exact static_limits hβ

theorem peak_floor (hn : 0 < n) (p : ℕ) : -1 ≤ maximum n p := by
  let x : Spin n := fun _ => false
  have hi := ((peak_int n p).const_mul (2*(-1:ℝ))).add
    (integrable_const (1-n*(-1:ℝ)^2))
  have hh := integral_mono hi (density_int hn p x (-1)) (by
    intro g
    simp only [Pi.add_apply,density]
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [below g x])
  simp only [Pi.add_apply] at hh
  rw [integral_add ((peak_int n p).const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul,density_mean hn] at hh
  rw [maximum,le_div_iff₀ (by positivity : (0:ℝ)<n)]
  linarith

theorem maximum_limits :
    Tendsto (fun p => liminf (fun n => maximum n p) atTop) atTop (𝓝 a) ∧
    Tendsto (fun p => limsup (fun n => maximum n p) atTop) atTop (𝓝 a) := by
  have he : ∀ᶠ p in atTop, edge p ≤ liminf (fun n => maximum n p) atTop ∧
      liminf (fun n => maximum n p) atTop ≤ limsup (fun n => maximum n p) atTop ∧
      limsup (fun n => maximum n p) atTop ≤ a := by
    filter_upwards [high_vertices] with p hp
    have hu : ∀ᶠ n : ℕ in atTop, maximum n p ≤ a :=
      (eventually_gt_atTop 0).mono fun _ hn => peak_upper hn p
    have hb : IsBoundedUnder (· ≥ ·) atTop (fun n => maximum n p) := by
      refine ⟨-1,?_⟩
      change ∀ᶠ n : ℕ in atTop, -1 ≤ maximum n p
      exact (eventually_gt_atTop 0).mono fun _ hn => peak_floor hn p
    exact ⟨hp.2.2.1,liminf_le_limsup ⟨a,hu⟩ hb,limsup_le_of_le hb.isCoboundedUnder_le hu⟩
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' edge_limit tendsto_const_nhds
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2.1.trans h.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' edge_limit tendsto_const_nhds
    (he.mono fun _ h => h.1.trans h.2.1) (he.mono fun _ h => h.2.2)⟩
end Paper3.High
