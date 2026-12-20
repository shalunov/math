module
public import SKGenericStrength

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}

theorem right_bracket (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    {J : Kern} (d : D ∈ optimizerSet β F 0) (a : FromRight β F J D)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ Z ∈ optimizerSet β F (t • J), |inner ℝ Z J - inner ℝ D J| < ε := by
  obtain ⟨u,Y,_,l,r⟩ := a
  have p : Tendsto (fun i => inner ℝ (Y i) J) atTop (𝓝 (inner ℝ D J)) := l.inner tendsto_const_nhds
  obtain ⟨i,hi⟩ := (p.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))).exists
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (r i).1)] with t ht q
  intro Z z
  have b := ordered_centers hg hb h (K:=0) (J:=J) (D:=D) (Y:=Z)
    (by simpa using d) (by simpa using z) (show 0 < t from ht)
  have c := ordered_centers hg hb h (K:=0) (J:=J) (D:=Z) (Y:=Y i)
    (by simpa using z) (by rw [zero_add];exact (r i).2) (show t < u i from q)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem oscillator_tube (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    {w : ℝ} (d : D ∈ optimizerSet β F 0) (a : FromRight β F (probeMark hb w) D)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (δ C : ℝ) (B : ∀ n, Set (Sample n)),
      0 < δ ∧ 0 < C ∧ SmallEvent disorder B ∧ ∀ᶠ n in atTop, ∀ g ∉ B n,
      (tiltedPathLaw Γ β (t • probeMark hb w) g).real
        {p | ε ≤ |oscProbe β (crossQ β p p) w - oscProbe β D w|} ≤ C * Real.exp (-(n*δ)) := by
  let J := probeMark hb w
  let r := ε/2/(‖J‖+1)
  have hr : 0 < r := by unfold r;positivity
  filter_upwards [right_bracket hg hb h d a (half_pos he)] with t ht
  obtain ⟨δ,C,B,v,u,b,z⟩ := marked_tube hg hb h (t • J) r hr
  refine ⟨δ,C,B,v,u,b,?_⟩
  filter_upwards [z] with n hn g j
  have := tilted_prob hg hb (t • J) g
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hn g j)
  intro p hp Y y
  by_contra! o
  have e := (abs_real_inner_le_norm (Qblock β p - Y) J).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  change dist (Qblock β p) Y < ε/2/(‖J‖+1) at o
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at o
  have f := e.trans_lt o
  rw [inner_sub_left] at f
  have m := ht Y y
  change |inner ℝ Y J - inner ℝ D J| < ε/2 at m
  change ε ≤ |oscProbe β (crossQ β p p) w - oscProbe β D w| at hp
  rw [← finite_probe hb,← probe_pair hb,real_inner_comm] at hp
  change ε ≤ |inner ℝ (Qblock β p) J - inner ℝ D J| at hp
  linarith [abs_sub_le (inner ℝ (Qblock β p) J) (inner ℝ Y J) (inner ℝ D J)]

theorem original_oscillator_selection (hg : 0 ≤ Γ) (hb : 0 < β) (w : ℝ) :
    let F := physicalF Γ β
    let J := probeMark hb w
    let P := fun t : ℝ => envelope β F (t • J)
    ∃ D ∈ optimizerSet β F 0, FromRight β F J D ∧
      (∀ Y ∈ optimizerSet β F 0, oscProbe β Y w ≤ oscProbe β D w) ∧
      HasDerivWithinAt P (oscProbe β D w) (Ioi 0) 0 ∧
      (∀ t, Tendsto (fun n => physicalPressure n Γ β (t • J)) atTop (𝓝 (P t))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (δ C : ℝ) (B : ∀ n, Set (Sample n)),
        0 < δ ∧ 0 < C ∧ SmallEvent disorder B ∧ ∀ᶠ n in atTop, ∀ g ∉ B n,
        (tiltedPathLaw Γ β (t • J) g).real
          {p | ε ≤ |oscProbe β (crossQ β p p) w - oscProbe β D w|} ≤ C * Real.exp (-(n*δ)) := by
  obtain ⟨D,d,a,m,r,l⟩ := probe_from_pressure hg hb w
  exact ⟨D,d,a,m,r,l,fun _ he => oscillator_tube hg hb (physicalF_exact hg hb) d a he⟩

-- REPORTS
end SK
end
end
#check SK.right_bracket
#print axioms SK.right_bracket
#check SK.oscillator_tube
#print axioms SK.oscillator_tube
#check SK.original_oscillator_selection
#print axioms SK.original_oscillator_selection
