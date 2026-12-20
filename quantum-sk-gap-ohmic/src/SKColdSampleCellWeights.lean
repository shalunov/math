module
public import SKColdSampleCellLimit
public import SKColdArrayGibbsSamples

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold

def sampleRetardedLabel {V : Type} (tag : ℝ → V) (a b : V) : Set (ℝ×ℝ) :=
  (tag ⁻¹' {a}).prod (tag ⁻¹' {b})

def sampleRetardedTerm {V : Type} (tag : ℝ → V) (K : ℝ → ℝ) (a b : V) : ℝ×ℝ → ℝ :=
  (sampleRetardedLabel tag a b).indicator (fun q => K (q.1-q.2))

def sampleRetardedMatrix {V : Type} (tag : ℝ → V) (T : ℝ) (K : ℝ → ℝ) (a b : V) : ℝ :=
  (∫ q, sampleRetardedTerm tag K a b q ∂((freeTime T).prod (freeTime T)))/2

private theorem sampleRetardedTerm_int {V : Type} [MeasurableSpace V]
    [MeasurableSingletonClass V] {tag : ℝ → V} (ht : Measurable tag)
    (T : ℝ) {K : ℝ → ℝ} {B : ℝ} (hK : Measurable K) (hB : 0≤B)
    (hKb : ∀ u,|K u|≤B) (a b : V) :
    Integrable (sampleRetardedTerm tag K a b) ((freeTime T).prod (freeTime T)) := by
  have hMeas : MeasurableSet (sampleRetardedLabel tag a b) :=
    (ht (measurableSet_singleton a)).prod (ht (measurableSet_singleton b))
  refine (integrable_const B).mono'
    (((hK.comp (measurable_fst.sub measurable_snd)).indicator hMeas).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs]
    by_cases h : q∈sampleRetardedLabel tag a b
    · rw [sampleRetardedTerm,indicator_of_mem h]
      exact hKb _
    · rw [sampleRetardedTerm,indicator_of_notMem h,abs_zero]
      exact hB

theorem sampleRetardedMatrix_nonneg {V : Type} (tag : ℝ → V) (T : ℝ)
    {K : ℝ → ℝ} (hK : ∀ u,0≤K u) (a b : V) :
    0≤sampleRetardedMatrix tag T K a b := by
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg
  intro q
  by_cases h : q∈sampleRetardedLabel tag a b
  · rw [sampleRetardedTerm,indicator_of_mem h]
    exact hK _
  · rw [sampleRetardedTerm,indicator_of_notMem h]
    exact le_rfl

/-- Actual same-label shrinking in physical time support and retarded bath. -/
theorem sampleRetardedMatrix_mono {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    {tag : ℝ → V} (ht : Measurable tag) {S T : ℝ} (hST : S≤T)
    {K L : ℝ → ℝ} {B C : ℝ} (hK : Measurable K) (hL : Measurable L)
    (hB : 0≤B) (hC : 0≤C) (hKb : ∀ u,|K u|≤B) (hLb : ∀ u,|L u|≤C)
    (hKn : ∀ u,0≤K u) (hKL : ∀ u,K u≤L u) (a b : V) :
    sampleRetardedMatrix tag S K a b≤sampleRetardedMatrix tag T L a b := by
  have hm : freeTime S≤freeTime T := by
    apply volume.restrict_mono_set
    intro u hu
    exact ⟨(neg_le_neg hST).trans hu.1,hu.2.trans hST⟩
  have hKint := sampleRetardedTerm_int ht T hK hB hKb a b
  have hLint := sampleRetardedTerm_int ht T hL hC hLb a b
  unfold sampleRetardedMatrix
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (integral_mono_measure (Measure.prod_mono hm hm) (Eventually.of_forall fun q => ?_) hKint).trans
    (integral_mono hKint hLint (fun q => ?_))
  · by_cases h : q∈sampleRetardedLabel tag a b
    · rw [sampleRetardedTerm,indicator_of_mem h]; exact hKn _
    · rw [sampleRetardedTerm,indicator_of_notMem h]
      exact le_rfl
  · by_cases h : q∈sampleRetardedLabel tag a b
    · rw [sampleRetardedTerm,indicator_of_mem h,sampleRetardedTerm,indicator_of_mem h]
      exact hKL _
    · rw [sampleRetardedTerm,indicator_of_notMem h,sampleRetardedTerm,indicator_of_notMem h]

/-- Exact finite ordered-label action on the *collapsed* sampled sites.
This representation already handles the terminal alias, because all cells
assigned the same tag simply add their physical weights. -/
theorem sampleCellAction_eq_matrix {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {tag : ℝ → V} (ht : Measurable tag)
    (T : ℝ) {K : ℝ → ℝ} {B : ℝ} (hK : Measurable K) (hB : 0≤B)
    (hKb : ∀ u,|K u|≤B) (spin : V → ℝ) (y : PathP) :
    sampleCellAction T K (fun _ t => spin (tag t)) y =
      ∑ a : V,∑ b : V,sampleRetardedMatrix tag T K a b*(spin a*spin b) := by
  have hp (q : ℝ×ℝ) : spin (tag q.1)*K (q.1-q.2)*spin (tag q.2) =
      ∑ a : V,∑ b : V,sampleRetardedTerm tag K a b q*(spin a*spin b) := by
    rw [Finset.sum_eq_single (tag q.1)]
    · rw [Finset.sum_eq_single (tag q.2)]
      · have h : q∈sampleRetardedLabel tag (tag q.1) (tag q.2) := ⟨rfl,rfl⟩
        rw [sampleRetardedTerm,indicator_of_mem h]
        ring
      · intro b _ hbad
        have h : q∉sampleRetardedLabel tag (tag q.1) b := fun e => hbad e.2.symm
        rw [sampleRetardedTerm,indicator_of_notMem h]
        simp
      · simp
    · intro a _ hbad
      apply Finset.sum_eq_zero
      intro b _
      have h : q∉sampleRetardedLabel tag a b := fun e => hbad e.1.symm
      rw [sampleRetardedTerm,indicator_of_notMem h]
      simp
    · simp
  unfold sampleCellAction
  simp_rw [hp]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ =>
    (sampleRetardedTerm_int ht T hK hB hKb a b).mul_const _))]
  simp_rw [integral_finsetSum _ (fun b _ =>
      (sampleRetardedTerm_int ht T hK hB hKb _ b).mul_const _),integral_mul_const,
      Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold sampleRetardedMatrix
  ring

end SKCold
end
#print axioms SKCold.sampleRetardedMatrix_mono
#print axioms SKCold.sampleCellAction_eq_matrix
