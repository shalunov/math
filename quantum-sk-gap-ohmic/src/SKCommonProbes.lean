module
public import SKGenericFamily

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β ε : ℝ} {F : Kern → ℝ} {K D : Kern}

def PositiveHarmonics (hb : 0 < β) (ε : ℝ) (L : Kern) :=
  ‖L‖ < ε ∧ ∃ w a : ℕ → ℝ, (∀ i, 0 < w i ∧ 0 < a i) ∧ Summable a ∧
    (∑' i, a i) < ε ∧ HasSum (fun i => a i • probeMark hb (w i)) L

def CommonProbes (β : ℝ) (F : Kern → ℝ) (K : Kern) :=
  ∀ D ∈ optimizerSet β F K, ∀ Y ∈ optimizerSet β F K,
    ∀ w : ℝ, oscProbe β D w = oscProbe β Y w

theorem positive_generic (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K : Kern) (he : 0 < ε) :
    ∃ L, PositiveHarmonics hb ε L ∧ CommonProbes β F (K + L) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℚ × ℕ)
  let v := fun (q : ℚ) (j : ℕ) => |(q:ℝ)| + 1/((j:ℝ)+1)
  let w := fun i => v (f i).1 (f i).2
  let J := fun i => probeMark hb (w i)
  have b (i) : ‖J i‖ ≤ 1 := probe_cap hb _
  obtain ⟨x,e⟩ := generic_family hg hb h K he b
  obtain ⟨a,c,p,t⟩ := multi_budget he b x
  refine ⟨multiMark ε J x,⟨t,w,fun i => intensity ε i (x i),
    fun i => ⟨by unfold w v;positivity,intensity_pos he _ _⟩,a,c,p.hasSum⟩,?_⟩
  intro D d Y y ω
  have m := osc_cont hb ((Lp.memLp D).integrable (by norm_num))
  have l := osc_cont hb ((Lp.memLp Y).integrable (by norm_num))
  refine Rat.denseRange_cast.induction_on ω (isClosed_eq m l) (fun q => ?_)
  have r : Tendsto (v q) atTop (𝓝 |(q:ℝ)|) := by
    simpa only [v,add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add |(q:ℝ)|
  have g : ∀ i, oscProbe β D (v q i) = oscProbe β Y (v q i) := by
    intro i
    obtain ⟨k,hk⟩ := hf (q,i)
    simpa only [J,w,hk,probe_pair] using e D d Y y k
  have u := tendsto_nhds_unique (((m.tendsto _).comp r).congr g) ((l.tendsto _).comp r)
  simpa only [oscProbe,oscillator,abs_abs] using u

theorem common_derivative (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (u : CommonProbes β F K) (d : D ∈ optimizerSet β F K) (w : ℝ) :
    HasDerivAt (fun t : ℝ => envelope β F (K+t • probeMark hb w)) (oscProbe β D w) 0 := by
  obtain ⟨A,a,_,l⟩ := left_slope hg hb h K (probeMark hb w)
  obtain ⟨B,b,_,r⟩ := right_slope hg hb h K (probeMark hb w)
  rw [probe_pair,u A a D d] at l
  rw [probe_pair,u B b D d] at r
  apply ((hasDerivWithinAt_Iio_iff_Iic.mp l).union (hasDerivWithinAt_Ioi_iff_Ici.mp r)).hasDerivAt
  rw [Iic_union_Ici]
  exact univ_mem

-- REPORTS
end SK
end
end
#check SK.positive_generic
#print axioms SK.positive_generic
#check SK.common_derivative
#print axioms SK.common_derivative
