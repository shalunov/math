module
public import SKSelectedSquare

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem nested_markov {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
    {μ : Measure P} {ν : Measure Q} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : P × Q → ℝ} (hf : Integrable f (μ.prod ν)) (nf : ∀ z, 0 ≤ f z)
    (T : Q → Set P) (A : Set P) (B : Set Q) {u d : ℝ} (hu : 0 < u) (hd : 0 < d)
    (a : μ.real A ≤ u/2) (c : ∀ z, z ∉ B → ∀ g, g ∉ A → g ∈ T z → d ≤ f (g,z)) :
    ν.real {z | u < μ.real (T z)} ≤ ν.real B + (∫ x, f x ∂μ.prod ν) / (d*(u/2)) := by
  let g := fun z => ∫ p, f (p,z) ∂μ
  let C := {z | d*(u/2) ≤ g z}
  have r : {z | u < μ.real (T z)} ≤ᵐ[ν] (B ∪ C : Set Q) := by
    filter_upwards [hf.prod_left_ae] with z i h
    by_cases b : z ∈ B
    · exact Or.inl b
    right
    let W := {x | d ≤ f (x,z)}
    have l : T z ⊆ A ∪ W := fun x t => or_iff_not_imp_left.mpr fun e => c z b x e t
    have w := (measureReal_mono l (measure_ne_top μ _)).trans (measureReal_union_le ..)
    have m : u/2 ≤ μ.real W := by change u < μ.real (T z) at h;linarith
    exact (mul_le_mul_of_nonneg_left m hd.le).trans
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => nf (x,z)) i d)
  refine (ENNReal.toReal_mono (measure_ne_top ν (B ∪ C)) (measure_mono_ae r)).trans
    ((measureReal_union_le B C).trans (add_le_add le_rfl ?_))
  rw [le_div_iff₀ (by positivity),mul_comm,integral_prod_symm _ hf]
  exact mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun z => integral_nonneg fun p => nf (p,z)) hf.integral_prod_right _

theorem excluded_square (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) {u : ℝ} (hu : 0 < u) :
    let X := shiftedMark (β^2/4) 0 D
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ a : ℕ → ℝ, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) →
      (powerLaw n).real (excludedDraws Γ β γ X n u a) ≤
        4*Real.exp (-(n:ℝ)) + (∫ z, liveSquare Γ β γ X a z ∂combinedLaw n) / c := by
  intro X
  obtain ⟨w,y,j⟩ := scalar_test_threshold hg hb hu
  obtain ⟨r,b,s⟩ := selected_original hg hb y
  obtain ⟨c,p,t⟩ := (s 0 (by simpa using b.le) D d).1
  refine ⟨w^3*(u/2),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,t,small_powers h b,
    (volume_exp_zero b 1).eventually (gt_mem_nhds y),
    (volume_exp_zero p 1).eventually (gt_mem_nhds (half_pos hu))] with n hn q l i o a ha
  simp only [one_mul] at i o
  let T := fun z : PowerDraw n => {g | u ≤ rowTest Γ β X (livePaths Γ β γ X a (g,z))}
  refine (nested_markov (μ:=disorder n) (ν:=powerLaw n)
    (live_square_int hg hb hn ha γ X) (fun z => integral_nonneg fun _ => sq_nonneg _)
    T (badBath Γ β r 0 D n) (badPowers n) hu (pow_pos y 3) (q.1.trans o.le) ?_).trans
    (add_le_add (power_rate hn) le_rfl)
  intro z hz g kg v
  have := cavity_prob hg hb X g
  have prob : IsProbabilityMeasure (livePaths Γ β γ X a (g,z)) := reweight_prob _ (draw_tame hn β γ ha hz)
  exact j n hn X _ prob (((q.2 g kg).2.2 _ (common_meas β γ a z)
    (fun f => (uniform_cost hn hz β γ a ha f).2.trans (l _ hz))).2.trans i.le) v

-- REPORTS
end SK
end
end
#check SK.nested_markov
#print axioms SK.nested_markov
#check SK.excluded_square
#print axioms SK.excluded_square
