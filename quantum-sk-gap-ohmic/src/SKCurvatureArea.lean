module
public import SKMeanSupport

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {x y d : ℝ}

open intervalIntegral

theorem second_area {M : ℝ → ℝ} {L : ℝ} (j : 0 ≤ L)
    (l : ∀ x ∈ Set.Icc (1:ℝ) 2, ∀ y ∈ Set.Icc (1:ℝ) 2, |M y-M x| ≤ L*|y-x|)
    (p : 0 < d) (q : d ≤ 1/2) :
    IntervalIntegrable (fun t => (M (t+d)-M t)+(M (t-d)-M t)) volume (1+d) (2-d) ∧
      (∫ t in 1+d..2-d, (M (t+d)-M t)+(M (t-d)-M t)) ≤ 2*L*d^2 := by
  let G := fun x => M (x+d) - M x
  let a := 1+d
  let b := 2-d
  have m : ContinuousOn M (Set.Icc (1:ℝ) 2) := by
    refine LipschitzOnWith.continuousOn (K:=⟨L,j⟩) (LipschitzOnWith.of_dist_le_mul ?_)
    intro x hx y hy
    simp only [Real.dist_eq]
    exact l y hy x hx
  have h : ContinuousOn G (Set.Icc 1 b) := by
    apply ContinuousOn.sub (m.comp (continuous_id.add continuous_const).continuousOn ?_)
    · exact m.mono (Set.Icc_subset_Icc le_rfl (sub_le_self _ p.le))
    intro t v
    exact ⟨v.1.trans (le_add_of_nonneg_right p.le), (le_sub_iff_add_le.mp v.2)⟩
  have w : a ≤ b := by unfold a b; linarith
  have c : 1 ≤ a-d := by unfold a;linarith
  have i {x y} (u : 1 ≤ x) (v : x ≤ y) (r : y ≤ b) : IntervalIntegrable G volume x y :=
    (h.mono (show Set.uIcc x y ⊆ Set.Icc 1 b by rw [Set.uIcc_of_le v]; exact Set.Icc_subset_Icc u r)).intervalIntegrable
  have u : a-d ≤ a := sub_le_self _ p.le
  have v : b-d ≤ b := sub_le_self _ p.le
  have y := sub_le_sub_right w d
  have g := i (c.trans u) w le_rfl
  have z := i c y v
  have f : IntervalIntegrable (fun t => G (t-d)) volume a b := by
    refine (h.comp (continuous_id.sub continuous_const).continuousOn ?_).intervalIntegrable
    rw [Set.uIcc_of_le w]
    exact fun t ht => ⟨c.trans (sub_le_sub_right ht.1 _),(sub_le_sub_right ht.2 d).trans v⟩
  have r (t : ℝ) (ht : 1 ≤ t-d) (k : t ≤ b) :
      |∫ x in t-d..t, G x| ≤ L*d*d := by
    have l1 : ∀ x ∈ Set.uIoc (t-d) t, ‖G x‖ ≤ L*d := by
      intro x hx
      rw [Set.uIoc_of_le (sub_le_self t p.le)] at hx
      rw [Real.norm_eq_abs]
      have xx := ht.trans hx.1.le
      simpa only [add_sub_cancel_left,abs_of_pos p] using
        l x ⟨xx,(hx.2.trans k).trans (sub_le_self _ p.le)⟩ (x+d)
        ⟨by linarith,le_sub_iff_add_le.mp (hx.2.trans k)⟩
    simpa only [Real.norm_eq_abs,sub_sub_cancel,abs_of_pos p] using norm_integral_le_of_norm_le_const l1
  have e : (fun t => (M (t+d)-M t)+(M (t-d)-M t)) = fun t => G t-G (t-d) := by
    funext t
    simp only [G,sub_add_cancel]
    ring
  rw [e]
  refine ⟨g.sub f,?_⟩
  change (∫ t in a..b, G t - G (t-d)) ≤ _
  rw [integral_sub g f,integral_comp_sub_right]
  have e1 := integral_add_adjacent_intervals (i c u w) g
  have e2 := integral_add_adjacent_intervals z (i (c.trans y) v le_rfl)
  linarith [(abs_le.mp (r a c w)).1,(abs_le.mp (r b (c.trans y) le_rfl)).2]

-- REPORTS
end SK
end
end
#check SK.second_area
#print axioms SK.second_area
