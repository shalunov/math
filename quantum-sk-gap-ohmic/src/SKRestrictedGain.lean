module
public import SKHarmonicGap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem gain_average_floor (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (γ : ℝ) (X : Kern)
    (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) :
    ringFree Γ β X - β^2/2 ≤ tensorGain n Γ β γ X a := by
  have s := tensor_gain_fubini hg hb hn γ ha X
  let c := ringFree Γ β X - β^2/2
  have b := integral_mono_ae (integrable_const c) s.1 (by
    filter_upwards [(common_average hn).1] with z r
    have v : Tame (commonTilt β γ a z) := ⟨common_meas β γ a z,seriesCap γ z,
      fun x => (common_price hn a ha z r β γ x).2⟩
    exact sub_le_comm.mp (gain_floor hg hb hn X v))
  rw [integral_const,probReal_univ,one_smul] at b
  exact b

theorem restricted_parameter (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ∈ Set.Icc (0:ℝ) (1/2)) (X : Kern) {e : ℝ}
    (S : Set (ℕ → ℝ)) (b : boxLaw.real S * (e+β^2/2) ≤ e/2)
    (l : boxGain Γ β γ X n < physicalF Γ β X + e/2) :
    ∃ a, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) ∧ a ∉ S ∧ tensorGain n Γ β γ X a < physicalF Γ β X + e := by
  by_contra! g
  let c := physicalF Γ β X + e
  have i := tensor_box_int hg hb hn h X
  have t : Integrable (fun a => c - tensorGain n Γ β γ X a) boxLaw :=
    (integrable_const _).sub i
  let T := {a : ℕ → ℝ | ¬ ∀ k, a k ∈ Set.Icc (1:ℝ) 2}
  have z : boxLaw T = 0 := ae_iff.mp box_support
  have y := mean_exception (S:=S ∪ T) t (le_refl (0:ℝ)) (C:=e+β^2/2) (by
    filter_upwards [box_support] with a ha
    unfold c
    linarith [gain_average_floor hg hb hn γ X ha,contact_ring_upper hg hb X])
    (by
      intro a w
      exact sub_nonpos.mpr (g a (by by_contra q; exact w (Or.inr q)) (fun j => w (Or.inl j))))
  rw [zero_add,integral_sub (integrable_const c) i,integral_const,probReal_univ,one_smul,
    measureReal_def,show boxLaw (S ∪ T) = boxLaw S from
      le_antisymm ((measure_union_le S T).trans (by rw [z,add_zero])) (measure_mono Set.subset_union_left)] at y
  unfold c at y
  unfold boxGain at l
  rw [measureReal_def] at b
  linarith

-- REPORTS
end SK
end
end
#check SK.gain_average_floor
#print axioms SK.gain_average_floor
#check SK.restricted_parameter
#print axioms SK.restricted_parameter
