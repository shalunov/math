module

public import Paper3.Threshold
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
theorem tail_region {v : ℝ} (hv : 3/5 ≤ v) (hr : r ∈ Set.Icc (4/5:ℝ) 1) (p : ℕ) :
    cost p v r - rate r ≤ v - a^2 + err p := by
  have hn : 0 ≤ r := by linarith [hr.1]
  have h₀ : h ((1-r)/2) - v * ratio (r^p) ≤ err p := by
    rcases le_total 4 ((p:ℝ)*(1-r)) with h₁|h₁
    · linarith [intermediate hv hr h₁,err_pos p]
    exact near_one (by rw [a_sq]; linarith [Real.log_two_lt_d9]) ⟨hn,hr.2⟩ h₁
  have he : cost p v r = v - v * ratio (r^p) := by
    unfold cost ratio
    field_simp
    ring
  rw [he,rate,a_sq]
  linarith

theorem Ready.estimates (hp : Ready p) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    cost p (edge p ^ 2) r ≤ rate r ∧ cost p (a^2) r ≤ rate r + err p := by
  rcases le_total r (4/5) with hu|hu
  · have hh := small hp.order hr.1 hu
    exact ⟨(cost_mono (by linarith [hp.square,err_pos p]) p hr.1).trans hh,
      hh.trans (le_add_of_nonneg_right (err_pos _).le)⟩
  have h₁ := tail_region (v:=edge p ^ 2) (r:=r) (by linarith [hp.square,hp.inside]) ⟨hu,hr.2⟩ p
  have h₂ := tail_region (v:=a^2) (r:=r) (by rw [a_sq]; linarith [Real.log_two_gt_d9]) ⟨hu,hr.2⟩ p
  constructor <;> linarith [hp.square,err_pos p]

def Guard (p : ℕ) (t d : ℝ) :=
  ∀ r ∈ Set.Icc (0:ℝ) 1, cost p (t^2) r ≤ rate r + d

theorem Ready.exact (hp : Ready p) (ht : 0 ≤ t) (hu : t ≤ edge p) : Guard p t 0 := by
  intro r hr
  rw [add_zero]
  exact (cost_mono (pow_le_pow_left₀ ht hu 2) _ hr.1).trans (hp.estimates hr).1

theorem Ready.guarded (hp : Ready p) : Guard p a (err p) := fun _ hr => (hp.estimates hr).2

theorem uniform :
    (∀ r ∈ Set.Icc (0:ℝ) 1, r^2/2 ≤ rate r) ∧
    ∀ᶠ p : ℕ in atTop, ∀ r ∈ Set.Icc (0:ℝ) 1,
      2*(edge p)^2*r^p/(1+r^p) ≤ rate r ∧ 2*a^2*r^p/(1+r^p) ≤ rate r + err p :=
  ⟨fun _ => quadratic,ready.mono fun _ hp _ => hp.estimates⟩
end Paper3.High
