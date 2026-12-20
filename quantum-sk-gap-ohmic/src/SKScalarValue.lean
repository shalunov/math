module
public import SKSelectedGrids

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

def ScalarValue (Γ : ℝ) (hb : 0 < β) (D X : Kern) (α : Measure ↥Band) (L : ℝ) :=
  (∀ m, ∃! ν : Measure (Edges m), Hierarchy α m ν) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ W : CovPanel m → ℝ, WickExtension m W →
      ∀ ν, Hierarchy α m ν → |L - scalarGrid Γ hb D X W ν| < δ

theorem value_unique {α : Measure ↥Band} {L R : ℝ} {hb : 0 < β}
    (a : ScalarValue Γ hb D X α L) (b : ScalarValue Γ hb D X α R) : L = R := by
  by_contra h
  have u : 0 < |L-R|/2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨m,t,c,d⟩ := ((eventually_gt_atTop (0:ℕ)).and ((a.2 _ u).and (b.2 _ u))).exists
  have : NeZero m := ⟨t.ne'⟩
  obtain ⟨W,w⟩ := wick_extension m
  obtain ⟨ν,q,_⟩ := a.1 m
  have f := c W w ν q
  have g := d W w ν q
  rw [abs_sub_comm R] at g
  linarith [abs_sub_le L (scalarGrid Γ hb D X W ν) R]

theorem actual_increment_limit (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ) :
    let X := shiftedMark (β^2/4) 0 D
    ∃ L, Tendsto (modelGain Γ β γ X N v) atTop (𝓝 L) ∧
      ScalarValue Γ hb D X (overlapMarginal ρ) L ∧ L ≤ physicalF Γ β X := by
  intro X
  let g := modelGain Γ β γ X N v
  have c : CauchySeq g := by
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    obtain ⟨m,p,u⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (selected_grids hg hb h d s (half_pos e))).exists
    have : NeZero m := ⟨p.ne'⟩
    obtain ⟨W,w⟩ := wick_extension m
    obtain ⟨n,r⟩ := eventually_atTop.1 (u W w _ (selected_hierarchy hg hb s m))
    refine ⟨n,fun i a j b => ?_⟩
    rw [Real.dist_eq]
    have l := r j b
    rw [abs_sub_comm] at l
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (r i a) l).trans_le (le_of_eq (add_halves ε)))
  obtain ⟨L,f⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨L,f,⟨joint_identification hg hb s,?_⟩,?_⟩
  · intro δ b
    filter_upwards [selected_grids hg hb h d s (half_pos b)] with m u W w ν r
    have j : |L - scalarGrid Γ hb D X W ν| ≤ δ/2 :=
      le_of_tendsto ((f.sub_const _).abs) ((u W w ν r).mono fun i y => y.le)
    exact j.trans_lt (half_lt_self b)
  have y := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (physicalF Γ β X)
  rw [add_zero] at y
  exact le_of_tendsto_of_tendsto' f y fun i => (s.matched.1.2.1 i).2.2.le

theorem selected_value (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    let X := shiftedMark (β^2/4) 0 D
    ∃ N v ρ L, SelectedArray Γ β γ X N v ρ ∧
      Tendsto (modelGain Γ β γ X N v) atTop (𝓝 L) ∧
      ScalarValue Γ hb D X (overlapMarginal ρ) L ∧ L ≤ physicalF Γ β X ∧
      (∀ᵐ z ∂overlapMarginal ρ, 0 ≤ z.val) ∧
      (secondMass ρ = 0 → matchedRowTest Γ β γ D) := by
  intro X
  obtain ⟨N,v,ρ,s⟩ := selected_array hg hb h d
  obtain ⟨L,f,g,u⟩ := actual_increment_limit hg hb h.2 d s
  exact ⟨N,v,ρ,L,s,f,g,u,marginal_positive hg hb s,array_row_test hg hb h.2 d s⟩

-- REPORTS
end SK
end
end
#check SK.value_unique
#print axioms SK.value_unique
#check SK.actual_increment_limit
#print axioms SK.actual_increment_limit
#check SK.selected_value
#print axioms SK.selected_value
