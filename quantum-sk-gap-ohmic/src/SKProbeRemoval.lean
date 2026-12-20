module
public import SKCommonProbes

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β ε : ℝ} {F : Kern → ℝ} {K D : Kern}

def ProbeTail (Γ β : ℝ) (K D : Kern) (r : ℝ) :=
  ∃ (δ C : ℝ) (B : ∀ n, Set (Sample n)),
    0 < δ ∧ 0 < C ∧ SmallEvent disorder B ∧ ∀ᶠ n in atTop, ∀ g ∉ B n,
    (tiltedPathLaw Γ β K g).real
      {p | ∃ w : ℝ, r ≤ |oscProbe β (crossQ β p p) w - oscProbe β D w|} ≤ C * Real.exp (-(n*δ))

theorem probe_change (hb : 0 < β) (D Y : Kern) (w : ℝ) :
    |oscProbe β D w - oscProbe β Y w| ≤ dist D Y := by
  rw [← probe_pair hb,← probe_pair hb,← inner_sub_left,dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (probe_cap hb w))

theorem common_tube (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (u : CommonProbes β F K) (d : D ∈ optimizerSet β F K) {Y : Kern}
    (he : 0 < ε) (q : dist D Y < ε/2) : ProbeTail Γ β K Y ε := by
  obtain ⟨δ,C,B,a,b,c,z⟩ := marked_tube hg hb h K _ (half_pos he)
  refine ⟨δ,C,B,a,b,c,?_⟩
  filter_upwards [z] with n hn g j
  have := tilted_prob hg hb K g
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hn g j)
  rintro p ⟨w,v⟩ A e
  have eq : oscProbe β (crossQ β p p) w = oscProbe β (Qblock β p) w := by
    rw [← finite_probe hb,← probe_pair hb,real_inner_comm]
  rw [eq] at v
  have l := probe_change hb (Qblock β p) A w
  rw [u A e D d] at l
  have r := (probe_change hb D Y w).trans_lt q
  linarith [abs_sub_le (oscProbe β (Qblock β p) w) (oscProbe β D w) (oscProbe β Y w)]

def HarmonicLimit (Γ : ℝ) (hb : 0 < β) (F : Kern → ℝ) (K D : Kern) :=
  ∃ L Y : ℕ → Kern, Tendsto L atTop (𝓝 0) ∧ Tendsto Y atTop (𝓝 D) ∧
    (∀ j : ℕ, PositiveHarmonics hb (1/((j:ℝ)+1)) (L j) ∧ CommonProbes β F (K + L j) ∧
      Y j ∈ optimizerSet β F (K + L j) ∧
      (∀ w, HasDerivAt (fun t : ℝ => envelope β F ((K + L j)+t • probeMark hb w))
        (oscProbe β (Y j) w) 0) ∧
      Tendsto (fun n => physicalPressure n Γ β (K + L j)) atTop (𝓝 (envelope β F (K + L j))) ∧
      ∀ r : ℝ, 0 < r → ProbeTail Γ β (K + L j) (Y j) r) ∧
    ∀ r : ℝ, 0 < r → ∀ᶠ j in atTop, ProbeTail Γ β (K + L j) D r

theorem harmonic_lift (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (K : Kern) :
    ∃ D ∈ optimizerSet β F K, HarmonicLimit Γ hb F K D := by
  choose L a c using fun j : ℕ => positive_generic hg hb h K (by positivity : 0 < 1/((j:ℝ)+1))
  have l : Tendsto L atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => norm_nonneg _) (fun i => (a i).1.le)
  have s : Tendsto (fun i => K + L i) atTop (𝓝 K) := by simpa using l.const_add K
  choose Y d using fun i => all_marks_attain hg hb h (K + L i)
  obtain ⟨A,φ,m,p,y⟩ := perturbed_subseq hg hb h s d
  refine ⟨A,y,L ∘ φ,Y ∘ φ,l.comp m.tendsto_atTop,p,fun j => ?_,fun r hr => ?_⟩
  · have q : 1 / ((φ j:ℝ)+1) ≤ 1 / ((j:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add_left (by exact_mod_cast m.id_le j) _
    obtain ⟨w,u,b,t,f,g⟩ := (a (φ j)).2
    exact ⟨⟨(a _).1.trans_le q,w,u,b,t,f.trans_le q,g⟩,c _,d _,
      common_derivative hg hb h (c _) (d _),marked_pressure_limit hg hb h _,
      fun r hr => common_tube hg hb h (c _) (d _) hr (by rw [Function.comp_apply,dist_self];exact half_pos hr)⟩
  · filter_upwards [p.eventually (Metric.ball_mem_nhds A (half_pos hr))] with i hi
    exact common_tube hg hb h (c _) (d _) hr hi

-- REPORTS
end SK
end
end
#check SK.probe_change
#print axioms SK.probe_change
#check SK.common_tube
#print axioms SK.common_tube
#check SK.harmonic_lift
#print axioms SK.harmonic_lift
