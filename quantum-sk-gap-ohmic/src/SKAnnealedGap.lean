module
public import SKGainConditional

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}

def idealAvg (Γ : ℝ) (hb : 0 < β) (γ : ℝ) (D X : Kern) (W : CovPanel m → ℝ)
    (n : ℕ) (a : ℕ → ℝ) :=
  ∫ z, idealTest Γ hb γ D X W a z ∂combinedLaw n

theorem annealed_gap [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) (w : WickExtension m W)
    (a : 0 < t) (e : 0 < ε) :
    let X := shiftedMark (β^2/4) 0 D
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ᶠ n in atTop, ∀ v : ℕ → ℝ, (∀ j, v j ∈ Set.Icc (1:ℝ) 2) →
      |tensorGain n Γ β γ X v - ringFree Γ β X - idealAvg Γ hb γ D X W n v| ≤
        sampleBill β D m n t ε r + Real.exp (-(n*c))*(2*gridBill β D) +
          4*Real.exp (-(n:ℝ))*(2*gridBill β D) := by
  intro X
  obtain ⟨r,b,H⟩ := selected_original hg hb e
  obtain ⟨c,p,u⟩ := (H 0 (by simpa using b.le) D d).1
  refine ⟨r,c,b,p,?_⟩
  filter_upwards [eventually_gt_atTop 0,u,small_powers h b,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/ε))] with n hn q l y v j
  have f : |1-cavityAmp n^2| ≤ ε := le_of_mul_le_mul_left
    ((cavity_bounds n).2.trans ((div_lt_iff₀ e).mp y).le) (by positivity : (0:ℝ)<n)
  have g : Integrable (idealTest Γ hb γ D X W v) ((disorder n).prod (powerLaw n)) :=
    sample_test_int hg hb hn j γ X (ideal_tame hg hb D X w)
  have v₁ := (tensor_gain_fubini hg hb hn γ j X).1
  let L := fun z : PowerDraw n => fixedGain Γ β X (commonTilt β γ v z) - ringFree Γ β X
  have v₂ : Integrable L (powerLaw n) := v₁.sub (integrable_const _)
  have v₃ : (∫ z, L z ∂powerLaw n) = tensorGain n Γ β γ X v - ringFree Γ β X := by
    unfold L
    rw [integral_sub v₁ (integrable_const _),integral_const,probReal_univ,one_smul];rfl
  have u₁ : 0 ≤ 2*gridBill β D := mul_nonneg (by norm_num) (grid_nonneg ..)
  have u₂ : 0 ≤ sampleBill β D m n t ε r := by
    unfold sampleBill samplingBill frameCost gridBill covBound;positivity
  rw [← v₃,idealAvg,combinedLaw,integral_prod_symm _ g]
  refine ae_cost_outside v₂ g.integral_prod_right (by positivity) u₁ _ (power_rate hn) ?_ ?_
  · filter_upwards [(common_average hn).1] with z t'
    have v' := vary_tame hn β γ j t' 0 (v 0)
    rw [Function.update_eq_self] at v'
    exact fixed_gap_cap hg hb hn D X w v'
  filter_upwards [g.prod_left_ae] with z iz o
  have v' := draw_tame hn β γ j o
  obtain ⟨k,k'⟩ := fixed_condition hg hb hn X v'
  unfold L
  rw [k']
  refine cost_outside k iz u₂ u₁ _ q.1 ?_ ?_
  · filter_upwards with J
    have := marked_bath_prob hg hb X v' J
    have : IsProbabilityMeasure (livePaths Γ β γ X v (J,z)) := marked_bath_prob hg hb X v' J
    exact (abs_sub ..).trans ((add_le_add (bathW_bound hg hb hn X _)
      (ideal_cap hg hb D X w (a:=v) (γ:=γ) (J,z))).trans_eq (by unfold gridBill;ring))
  intro J o'
  have := marked_bath_prob hg hb X v' J
  exact one_bath_sample hg hb hn w X (μ:=markedBath Γ β X (commonTilt β γ v z) J)
    ((q.2 J o').2.2 _ (common_meas β γ v z) (fun x => (uniform_cost hn o β γ v j x).2.trans (l _ o)))
    e f a

-- REPORTS
end SK
end
end
#check SK.annealed_gap
#print axioms SK.annealed_gap
