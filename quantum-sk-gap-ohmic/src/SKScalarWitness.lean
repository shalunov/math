module
public import SKGoodDraw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

variable {u q r : ℝ} {K D : Kern}

def scalarFrequency (Γ β : ℝ) (X : Kern) (V : History n → ℝ) (q δ : ℝ) :=
  (bondLaw n).real {J | δ ≤ (perturbedPair Γ β X (padBonds J) V).real (scalarEvent β q n)}

def testedFrequency (Γ β : ℝ) (X : Kern) (V : History n → ℝ) (u : ℝ) :=
  (disorder n).real {g | u ≤ rowTest Γ β X (markedBath Γ β X V g)}

theorem test_to_scalar (hg : 0 ≤ Γ) (hb : 0 < β)
    {δ w : ℝ} (lq : q ≤ w) (ld : δ ≤ w)
    (s : ∀ μ : Measure (History n), IsProbabilityMeasure μ →
      (μ.prod μ).real (nonstaticEvent β w n) ≤ w →
      (μ.prod μ).real (scalarEvent β w n) ≤ w → rowTest Γ β X μ < u)
    (v : Tame V) (j : Real.exp (-(n*r)) ≤ w)
    (p : ∀ J : Bonds n, padBonds J ∉ badBath Γ β r K D n →
      Suppressed β w r D (markedBath Γ β X V (padBonds J))) :
    testedFrequency Γ β X V u ≤ (bondLaw n).real (padBonds ⁻¹' badBath Γ β r K D n) +
      scalarFrequency Γ β X V q δ := by
  let A := padBonds ⁻¹' badBath Γ β r K D n
  let B := {J : Bonds n | δ ≤ (perturbedPair Γ β X (padBonds J) V).real (scalarEvent β q n)}
  refine (marked_bath_event hg hb X V (fun μ => u ≤ rowTest Γ β X μ)).trans
    ((measureReal_mono (s₂:=A ∪ B) ?_ (measure_ne_top _ _)).trans (measureReal_union_le ..))
  intro J z
  by_cases f : J ∈ A
  · exact Or.inl f
  right
  let μ := markedBath Γ β X V (padBonds J)
  have m : IsProbabilityMeasure μ := marked_bath_prob hg hb X v _
  by_contra a
  have b : (μ.prod μ).real (scalarEvent β q n) < δ := lt_of_not_ge a
  have c : scalarEvent β w n ⊆ scalarEvent β q n := fun _ y => lq.trans y
  exact (s μ m ((p J f).2.trans j) ((measureReal_mono c
    (measure_ne_top _ _)).trans (b.le.trans ld))).not_ge z

theorem scalar_witness (hg : 0 ≤ Γ) (hb : 0 < β) {e : ℝ} (he : 0 < e) :
    ∃ q δ r : ℝ, q ∈ Set.Ioc (0:ℝ) 1 ∧ 0 < δ ∧ 0 < r ∧
      ∀ K : Kern, ‖K‖ ≤ r → ∀ D ∈ optimizerSet β (physicalF Γ β) K,
        let X := shiftedMark (β^2/4) K D
        ∀ᶠ n in atTop, ∀ V : History n → ℝ, Measurable V → (∀ p, |V p| ≤ n*r/4) →
          e < ringFree Γ β X - fixedGain Γ β X V → δ < scalarFrequency Γ β X V q δ := by
  obtain ⟨u,hu,z⟩ := tested_floor hg hb he
  obtain ⟨w,hw,s⟩ := scalar_test_small hg hb hu
  obtain ⟨r,hr,p⟩ := selected_original hg hb hw
  refine ⟨min w 1,min w (u/2),r,⟨by positivity,min_le_right ..⟩,by positivity,hr,?_⟩
  intro K a D d X
  obtain ⟨c,hc,y⟩ := (p K a D d).2
  have i := (volume_exp_zero hc 1).eventually (gt_mem_nhds (half_pos hu))
  have j := (volume_exp_zero hr 1).eventually (gt_mem_nhds hw)
  filter_upwards [eventually_gt_atTop 0,i,j,y] with n hn t b f V m v l
  simp only [one_mul] at t b
  have g := test_to_scalar (X:=X) (K:=K) (D:=D) hg hb (min_le_left w 1)
    (min_le_left w (u/2)) (s n hn X) (V:=V) ⟨m,_,v⟩ b.le
    (fun J h => (f.2 J h).2.2 V m v)
  have o : u < testedFrequency Γ β X V u :=
    lt_of_not_ge (fun x => l.not_ge (z n hn X V ⟨m,_,v⟩ x))
  linarith [min_le_right w (u/2),f.1]

-- REPORTS
end SK
end
end
#check SK.test_to_scalar
#print axioms SK.test_to_scalar
#check SK.scalar_witness
#print axioms SK.scalar_witness
