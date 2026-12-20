module
public import SKRVariation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

theorem dual_touch (h : dualRegular hb x j) (e : rowReturn x.1 j p)
    (u : ∃ᶠ n in atTop, t*b ≤ t*cloneRetainedScalar hb x j (p n)) :
    (1-t)^2 * cloneActualDualRadius hb x j + 2*t*b - t^2 ≤ cloneActualDualRadius hb x j := by
  let F := fun z : ℝ => (1-t)^2*z + 2*t*b - t^2
  have c : IsClosed {z | F z ≤ cloneActualDualRadius hb x j} :=
    isClosed_le (by unfold F; fun_prop) continuous_const
  apply (show closure (cloneDualRadiusCandidates hb x j) ⊆ _ from
    closure_minimal _ c) (csSup_mem_closure ⟨0,clone_dual_radius_zero_mem hb x j⟩ h.2)
  rintro z ⟨m,r,hr,v,g⟩
  let L := dualPair hb x j r v
  have w : Tendsto (fun n => F z + 2*t*(1-t)*(L-dualPair hb x (p n) r v)) atTop (𝓝 (F z)) := by
    have q := ((row_pair hb e r hr v).const_sub L).const_mul (2*t*(1-t))
    simpa only [L,sub_self,mul_zero,add_zero] using q.const_add (F z)
  have b' : ∀ᶠ n in atTop, p n ≠ j ∧ p n ∉ Set.range r := by
    filter_upwards [e.1.eventually (eventually_gt_atTop j),
      eventually_all.mpr (fun i => e.1.eventually (eventually_gt_atTop (r i)))] with n a l
    exact ⟨a.ne',by rintro ⟨i,hi⟩; exact (l i).ne hi⟩
  apply le_of_tendsto_of_frequently w
  apply (u.and_eventually b').mono
  rintro n ⟨l,g₁,g₂⟩
  have a := dual_variation h r hr v t g₁ g₂
  change z = 2*L - reflectPanelQuad v (dualMatrix hb x r) at g
  unfold F
  rw [g]
  unfold L
  linarith only [a,l]

theorem dual_no_escape (h : dualRegular hb x j) (e : rowReturn x.1 j p)
    (u : ∃ᶠ n in atTop, (b-cloneActualDualRadius hb x j)*b ≤
      (b-cloneActualDualRadius hb x j)*cloneRetainedScalar hb x j (p n)) :
    b = cloneActualDualRadius hb x j := by
  have a := dual_touch h e u
  have k : 0 ≤ cloneActualDualRadius hb x j := le_csSup h.2 (clone_dual_radius_zero_mem hb x j)
  by_contra w
  have z := mul_pos (show 0 < 1 + cloneActualDualRadius hb x j by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr w))
  linarith only [a,z]

theorem neighbor_radius (h : dualRegular hb x j) (e : rowReturn x.1 j p) :
    Tendsto (fun n => cloneRetainedScalar hb x j (p n)) atTop (𝓝 (cloneActualDualRadius hb x j)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb'
    by_contra v
    apply hb'.ne
    apply dual_no_escape h e
    exact (show ∃ᶠ n in atTop, ¬ b < cloneRetainedScalar hb x j (p n) from not_eventually.mp v).mono
      fun n l => mul_le_mul_of_nonpos_left (le_of_not_gt l) (sub_nonpos.mpr hb'.le)
  · intro b hb'
    by_contra v
    apply hb'.ne'
    apply dual_no_escape h e
    exact (show ∃ᶠ n in atTop, ¬ cloneRetainedScalar hb x j (p n) < b from not_eventually.mp v).mono
      fun n l => mul_le_mul_of_nonneg_left (le_of_not_gt l) (sub_nonneg.mpr hb'.le)

-- REPORTS
end SK
end
end
#check SK.dual_touch
#print axioms SK.dual_touch
#check SK.dual_no_escape
#print axioms SK.dual_no_escape
#check SK.neighbor_radius
#print axioms SK.neighbor_radius
