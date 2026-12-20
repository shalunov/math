module
public import SKColdPhysicalLinePositive

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical
namespace SKCold

/-- The same physical containing-window update, before imposing a unit
bound on the *input*. The output already is bounded by one. -/
def uncappedFreeWindowResponse (μ : Measure PathP) (K : ℝ→ℝ) (T : ℕ) (t : ℝ) : ℝ :=
  if |t|<(T:ℝ) then freeResponse μ T K (fun y=>signP y 0*signP y t) else -1

def uncappedFreeLineValue (μ : Measure PathP) (K : ℝ→ℝ) (t : ℝ) : ℝ :=
  ⨆ T : ℕ,uncappedFreeWindowResponse μ K T t

theorem uncappedFreeLineValue_eq {μ : Measure PathP} [IsProbabilityMeasure μ] (K : ColdIterBath) (t : ℝ) :
    uncappedFreeLineValue μ K.val t=(physicalFreeLineUpdate μ K).val t := rfl

theorem uncappedFreeLineValue_meas {μ : Measure PathP} [IsProbabilityMeasure μ]
    {K : ℝ→ℝ} (hK : Measurable K) : Measurable (uncappedFreeLineValue μ K) := by
  apply Measurable.iSup
  intro T
  exact Measurable.ite
    (measurableSet_lt (by fun_prop : Measurable (fun t : ℝ => |t|)) measurable_const)
    (freePairResponse_meas (T:ℝ) 0 hK) measurable_const

theorem uncappedFreeWindowResponse_abs {μ : Measure PathP} [IsProbabilityMeasure μ]
    {K : ℝ→ℝ} {B : ℝ} (hK : Measurable K) (hKb : ∀ x,|K x|≤B) (T : ℕ) (t : ℝ) :
    |uncappedFreeWindowResponse μ K T t|≤1 := by
  unfold uncappedFreeWindowResponse
  split
  · exact freePairResponse_abs_le_one _ _ _ hK hKb
  · norm_num

theorem uncappedFreeWindowResponse_le {μ : Measure PathP} [IsProbabilityMeasure μ]
    {K : ℝ→ℝ} {B : ℝ} (hK : Measurable K) (hKb : ∀ x,|K x|≤B) (T : ℕ) (t : ℝ) :
    uncappedFreeWindowResponse μ K T t≤uncappedFreeLineValue μ K t := by
  have hA : BddAbove (range fun n : ℕ => uncappedFreeWindowResponse μ K n t) := by
    refine ⟨1,?_⟩
    rintro x ⟨n,rfl⟩
    exact (abs_le.mp (uncappedFreeWindowResponse_abs hK hKb n t)).2
  exact le_ciSup hA T

theorem uncappedFreeLineValue_nonneg {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {K : ℝ→ℝ} {B : ℝ}
    (hK : Measurable K) (hB : 0≤B) (hKb : ∀ x,|K x|≤B) (hn : ∀ x,0≤K x) (t : ℝ) :
    0≤uncappedFreeLineValue μ K t := by
  obtain ⟨T,hT⟩ := exists_nat_gt |t|
  have hN : 0≤(T:ℝ) := Nat.cast_nonneg T
  have ht := abs_lt.mp hT
  have hl := uncappedFreeWindowResponse_le (μ:=μ) hK hKb T t
  rw [uncappedFreeWindowResponse,if_pos hT] at hl
  exact (physicalFreeWindow_pair_nonneg μ prior hΓ ⟨neg_nonpos.mpr hN,hN⟩
    ⟨ht.1.le,ht.2.le⟩ hK hB hKb hn).trans hl

theorem uncappedFreeLineValue_has_window {μ : Measure PathP} [IsProbabilityMeasure μ]
    {K : ℝ→ℝ} {B : ℝ} (hK : Measurable K) (hKb : ∀ u,|K u|≤B) (t : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ T : ℕ, |t|<(T:ℝ) ∧ uncappedFreeLineValue μ K t-ε <
      freeResponse μ T K (fun y=>signP y 0*signP y t) := by
  let G := fun T : ℕ => uncappedFreeWindowResponse μ K T t
  have hT : ∃ T : ℕ,uncappedFreeLineValue μ K t-ε<G T := by
    by_contra! h
    have hs := ciSup_le h
    change uncappedFreeLineValue μ K t≤uncappedFreeLineValue μ K t-ε at hs
    linarith
  obtain ⟨T,hT⟩ := hT
  by_cases hT' : |t|<(T:ℝ)
  · exact ⟨T,hT',by simpa only [G,uncappedFreeWindowResponse,if_pos hT'] using hT⟩
  · obtain ⟨V,hV⟩ := exists_nat_gt |t|
    have hT₁ : uncappedFreeLineValue μ K t-ε<(-1:ℝ) := by
      simpa only [G,uncappedFreeWindowResponse,if_neg hT'] using hT
    have hV₁ := (abs_le.mp (freePairResponse_abs_le_one (μ:=μ) V 0 t hK hKb)).1
    exact ⟨V,hV,hT₁.trans_le hV₁⟩

end SKCold
end
#print axioms SKCold.uncappedFreeLineValue_eq
#print axioms SKCold.uncappedFreeLineValue_nonneg
#print axioms SKCold.uncappedFreeLineValue_has_window
