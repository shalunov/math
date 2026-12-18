module

public import Paper3.PairMoment
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
variable {s t : ℝ}
def twoJumps (s t : ℝ) := {y : ℕ → ℝ |
  y 1 ∈ Set.Ioo (0:ℝ) 2 ∧ s < y 2 ∧ y 2 < t ∧ t < y 3}

theorem two_open (s t : ℝ) : IsOpen (twoJumps s t) :=
  (isOpen_Ioo.preimage (continuous_apply 1)).inter
    ((isOpen_lt continuous_const (continuous_apply 2)).inter
      ((isOpen_lt (continuous_apply 2) continuous_const).inter
        (isOpen_lt continuous_const (continuous_apply 3))))

theorem two_pair {w : Loop} (hw : code w ∈ twoJumps s t) : pair w (s,t) = -1 := by
  obtain ⟨⟨hl,hr⟩,ha,hb,hc⟩ := hw
  rcases w with ⟨b,k,x⟩
  change (0:ℝ)<k at hl
  change (k:ℝ)<2 at hr
  have hk : k = 1 := by
    have h₁ : 0 < k := by exact_mod_cast hl
    have h₂ : k < 2 := by exact_mod_cast hr
    omega
  subst k
  let a := fun i : Fin 2 => x i
  change s < a (Tuple.sort a 0) at ha
  change a (Tuple.sort a 0) < t at hb
  change t < a (Tuple.sort a 1) at hc
  have hx : (Tuple.sort a 0 = 0 ∧ Tuple.sort a 1 = 1) ∨
      (Tuple.sort a 0 = 1 ∧ Tuple.sort a 1 = 0) := by
    have hne : Tuple.sort a 0 ≠ Tuple.sort a 1 := (Tuple.sort a).injective.ne (by decide)
    omega
  rcases hx with ⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;>
    rw [h₀] at ha hb <;> rw [h₁] at hc <;>
    simp only [a,Fin.val_zero,Fin.val_one] at ha hb hc <;>
    cases b <;> norm_num [-sum_boole,pair,Paper3.value,show 2 = Nat.succ 1 by rfl,sum_range_succ,pm,not_le.mpr ha,
      hb.le,not_le.mpr hc,not_le.mpr (lt_trans (ha.trans hb) hc)]

theorem two_mass (hs : 0 ≤ s) (hst : s < t) (ht : t < β) (hΓ : 0 < Γ) :
    0 < bare β Γ (code ⁻¹' twoJumps s t) := by
  let S := code ⁻¹' twoJumps s t
  have hm : MeasurableSet S := code_meas (two_open s t).measurableSet
  have hh : 0 < (cube β 1).map (encode 1 false) S := by
    let A (i : Fin (2*1)) := if i = 0 then Set.Ioo s t else Set.Ioo t β
    have hp (i : Fin (2*1)) : 0 < clock β (A i) := by
      rw [Measure.restrict_apply (by unfold A; split <;> exact measurableSet_Ioo),
        Set.inter_eq_self_of_subset_left (show A i ⊆ Set.Icc (0:ℝ) β by
          intro y hy; unfold A at hy; split at hy <;>
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩)]
      unfold A
      split <;> rw [Real.volume_Ioo,ENNReal.ofReal_pos] <;> linarith
    rw [Measure.map_apply (encode_meas _ _) hm]
    have hb : 0 < cube β 1 (Set.univ.pi A) := by
      rw [cube,Measure.pi_pi]
      exact pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => (hp i).ne')
    refine hb.trans_le (measure_mono ?_)
    intro x hx
    have h0 : x 0 ∈ Set.Ioo s t := (Set.mem_univ_pi.mp hx 0)
    have h1 : x 1 ∈ Set.Ioo t β := by simpa [A] using Set.mem_univ_pi.mp hx 1
    have ho : Monotone x := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact (h0.2.trans h1.1).le | exact False.elim (by revert hij; decide)
    have hsort : ranked x = x := (Tuple.comp_sort_eq_comp_iff_monotone
      (σ:=Equiv.refl _) (f:=x) |>.mpr ho).symm
    change code (encode 1 false x) ∈ twoJumps s t
    refine ⟨by norm_num [code,encode],?_⟩
    simp only [code,encode,clocks,Fin.isLt,dif_pos,Fin.eta]
    change s < ranked x 0 ∧ ranked x 0 < t ∧ t < ranked x 1
    rw [hsort]
    exact ⟨h0.1,h0.2,h1.1⟩
  rw [bare,Measure.sum_apply _ hm]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 1)
  rw [Measure.smul_apply,smul_eq_mul,Measure.add_apply]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (hh.trans_le le_self_add).ne')
end Paper3.Lap
