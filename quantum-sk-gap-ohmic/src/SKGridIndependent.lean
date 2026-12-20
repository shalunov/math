module
public import SKSelectedRealization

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
variable {W' : CovPanel m → ℝ}

theorem amp_eventually (e : 0 < ε) : ∀ᶠ n in atTop, 0 < n ∧ |1-cavityAmp n^2| ≤ ε := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/ε))] with n hn y
  exact ⟨hn,le_of_mul_le_mul_left ((cavity_bounds n).2.trans
    ((div_lt_iff₀ e).mp y).le) (by positivity : (0:ℝ)<n)⟩

theorem two_errors {a b c d r z u t : ℝ} (i : |z-a| ≤ r*t) (j : |u-c| ≤ r*t)
    (k : |z-b| ≤ r*t) (g : |u-d| ≤ r*t) : |a-b| + |c-d| ≤ 0 + 4*r*t := by
  rw [abs_sub_comm] at i j
  linarith [abs_sub_le a z b,abs_sub_le c u d]

theorem empirical_independent
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (w : WickExtension m W) (v' : WickExtension m W')
    (y : Fin m → History 1) :
    let u := edgeOf m (firstPanel m x)
    W (zPanel hb D u y) = W' (zPanel hb D u y) ∧ W (yPanel hb D u) = W' (yPanel hb D u) := by
  intro u
  let Z := fun p : ReplicaPanel m => zPanel hb D (edgeOf m p) y
  let Y := fun p : ReplicaPanel m => yPanel hb D (edgeOf m p)
  let F := fun p => |W (Z p) - W' (Z p)| + |W (Y p) - W' (Y p)|
  have z : Continuous Z := (zpanel_cont hb D y).comp (edge_cont m)
  have r : Continuous Y := (ypanel_cont hb D m).comp (edge_cont m)
  have l : Continuous F := ((w.1.continuous.comp z).sub (v'.1.continuous.comp z)).abs.add
    ((w.1.continuous.comp r).sub (v'.1.continuous.comp r)).abs
  have a : F (firstPanel m x) ≤ 0 := by
    refine support_lift hg hb h d s hx l (C:=4*frameCost β D) ?_
    intro δ e
    filter_upwards [amp_eventually e] with n b p f
    obtain ⟨i,j⟩ := frame_errors b.1 hb w e b.2 p f y
    obtain ⟨k,g⟩ := frame_errors b.1 hb v' e b.2 p f y
    exact two_errors i j k g
  unfold F at a
  have q := le_antisymm a (add_nonneg (abs_nonneg _) (abs_nonneg _))
  obtain ⟨i,j⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp q
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp i),sub_eq_zero.mp (abs_eq_zero.mp j)⟩

theorem grid_independent [NeZero m]
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    {ν : Measure (Edges m)} (r : Hierarchy (overlapMarginal ρ) m ν)
    (w : WickExtension m W) (u : WickExtension m W') (X : Kern) :
    scalarGrid Γ hb D X W ν = scalarGrid Γ hb D X W' ν := by
  have := ring_prob hg hb X
  have f : Measurable (fun x => edgeOf m (firstPanel m x)) :=
    ((edge_cont m).comp (first_panel_cont m)).measurable
  rw [hierarchy_unique r (selected_hierarchy hg hb s m),scalarGrid,scalarGrid,jointOverlaps,
    integral_map f.aemeasurable (scalar_sample_cont (ν:=ringLaw Γ β X) hb D w).aestronglyMeasurable,
    integral_map f.aemeasurable (scalar_sample_cont (ν:=ringLaw Γ β X) hb D u).aestronglyMeasurable]
  apply congrArg (ringFree Γ β X + ·)
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with x q
  have j := empirical_independent hg hb h d s q w u
  obtain ⟨y,_⟩ := (Eventually.of_forall (fun _ : Fin m → History 1 => trivial) :
    ∀ᵐ _ ∂iidPaths (ringLaw Γ β X) m, True).exists
  unfold scalarSample
  exact congrArg₂ (· - ·) (integral_congr_ae (Eventually.of_forall fun t => (j t).1)) (j y).2

-- REPORTS
end SK
end
end
#check SK.amp_eventually
#print axioms SK.amp_eventually
#check SK.two_errors
#print axioms SK.two_errors
#check SK.empirical_independent
#print axioms SK.empirical_independent
#check SK.grid_independent
#print axioms SK.grid_independent
