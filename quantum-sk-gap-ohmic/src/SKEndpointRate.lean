module
public import SKGramExclusion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem endpoint_bound {q r : ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
    (b : Suppressed β ε r D μ)
    (u : scalarEvent β q n ⊆ nonstaticEvent β ε n ∪
      (farBath β ε D n ×ˢ Set.univ ∪ Set.univ ×ˢ farBath β ε D n)) :
    (μ.prod μ).real (scalarEvent β q n) ≤ 3*Real.exp (-(n*r)) := by
  refine (measureReal_mono u (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add b.2 (measureReal_union_le _ _)).trans ?_))
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one,one_mul]
  linarith [b.1]

theorem contact_positive (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) K) : positiveClock D := by
  obtain ⟨z,rfl,_⟩ := (contact_iff_dual hg hb (physicalF_exact hg hb) K D).mp d
  exact effective_positive hg hb (physicalF_exact hg hb) z

def perturbedPair (Γ β : ℝ) (X : Kern) (g : Sample n) (V : History n → ℝ) :=
  let μ := reweight (cavityBath Γ β X g) V
  μ.prod μ

theorem endpoint_rate (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) {q : ℝ}
    (l : ¬ positiveClock (D-q • probeMark hb 0)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ᶠ n in atTop,
      (bondLaw n).real (padBonds ⁻¹' badBath Γ β r 0 D n) ≤ Real.exp (-(n*c)) ∧
      ∀ J : Bonds n, padBonds J ∉ badBath Γ β r 0 D n →
        ∀ V : History n → ℝ, Measurable V → (∀ p, |V p| ≤ n*r/4) →
        (perturbedPair Γ β (ringField β 1 D) (padBonds J) V).real (scalarEvent β q n) ≤
          3*Real.exp (-(n*r)) := by
  obtain ⟨ε,p,h⟩ := scalar_exclusion hb (contact_positive hg hb d) l
  obtain ⟨r,a,b⟩ := selected_original hg hb p
  obtain ⟨c,j,m⟩ := (b 0 (by simpa using a.le) D d).2
  refine ⟨r,c,a,j,?_⟩
  filter_upwards [m] with n u
  refine ⟨u.1,fun J v V t w => ?_⟩
  have z := (u.2 J v).2.2 V t w
  let X := shiftedMark (β^2/4) 0 D
  have := cavity_prob hg hb X (padBonds J)
  have := reweight_prob (cavityBath Γ β X (padBonds J)) (V:=V) ⟨t,_,w⟩
  rw [show ringField β 1 D = X by simp [ringField,circleScale,X,shiftedMark]]
  exact endpoint_bound z (h n)

-- REPORTS
end SK
end
end
#check SK.endpoint_bound
#print axioms SK.endpoint_bound
#check SK.contact_positive
#print axioms SK.contact_positive
#check SK.endpoint_rate
#print axioms SK.endpoint_rate
