module

public import PhysicalCell
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace Paper3.PhysicalGlue
variable {n : ℕ}
open Paper3.Cut

def loopMaskedReward (L : ℝ) (V : Spin n → ℝ) (E : Set (Paths n)) : Paths n → ℝ :=
  E.indicator (fun ω => Real.exp (actionV L V ω))

theorem loopMasked_meas (L : ℝ) (V : Spin n → ℝ) {E : Set (Paths n)} (hE : MeasurableSet E) :
    Measurable (loopMaskedReward L V E) := (measurable_actionV V L).exp.indicator hE

theorem masked_original_cell (V : Spin n → ℝ) (x : Spin n) (q : Profile n)
    {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) {E : Set (Paths n)} (hE : MeasurableSet E) :
    (∫ ω in cell x q, loopMaskedReward L V E ω ∂bareN n L Γ) =
      Γ^(2 * ∑ i, q i) / (2:ℝ)^n *
      ((∫ u, loopMaskedReward L V E (pack x q u) ∂boxes L q) / symmetryFactor q) := by
  rw [cell_restrict x q hL hΓ,integral_smul_measure,ENNReal.toReal_prod,
    integral_map (pack_meas _ _).aemeasurable (loopMasked_meas L V hE).aestronglyMeasurable]
  have hh i : (ENNReal.ofReal (weight Γ (q i))).toReal = weight Γ (q i) :=
    ENNReal.toReal_ofReal (by unfold weight; positivity)
  simp only [hh,smul_eq_mul]
  simp only [weight,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum,← mul_sum]
  unfold symmetryFactor
  ring

def maskedOriginalTerm (L Γ : ℝ) (V : Spin n → ℝ) (E : Set (Paths n)) (k : ℕ) : ℝ :=
  ∫ ω in sector n k, loopMaskedReward L V E ω ∂bareN n L Γ

theorem masked_integrable (V : Spin n → ℝ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    {E : Set (Paths n)} (hE : MeasurableSet E) :
    Integrable (loopMaskedReward L V E) (bareN n L Γ) :=
  (reward_integrableV V hL hΓ).indicator hE

theorem masked_original_term_exact (V : Spin n → ℝ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    {E : Set (Paths n)} (hE : MeasurableSet E) (k : ℕ) :
    maskedOriginalTerm L Γ V E k =
      ∑ a ∈ (univ : Finset (Spin n)) ×ˢ profiles n k,
        Γ^(2 * ∑ i, a.2 i) / (2:ℝ)^n *
        ((∫ u, loopMaskedReward L V E (pack a.1 a.2 u) ∂boxes L a.2) / symmetryFactor a.2) := by
  unfold maskedOriginalTerm
  rw [sector_cells,integral_biUnion_finset _ (fun a _ => cell_meas a.1 a.2)
    (fun _ _ _ _ h => category_disjoint h) (fun a _ => (masked_integrable V hL hΓ hE).integrableOn)]
  apply sum_congr rfl
  intro a ha
  exact masked_original_cell V a.1 a.2 hL hΓ hE

theorem masked_original_nonneg (L Γ : ℝ) (V : Spin n → ℝ) (E : Set (Paths n)) (k : ℕ) :
    0 ≤ maskedOriginalTerm L Γ V E k := by
  unfold maskedOriginalTerm loopMaskedReward
  exact integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem masked_original_cap_limit (V : Spin n → ℝ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    {E : Set (Paths n)} (hE : MeasurableSet E) :
    Tendsto (fun K => ∑ k ∈ range K, maskedOriginalTerm L Γ V E k) atTop
      (𝓝 (∫ ω in E, Real.exp (actionV L V ω) ∂bareN n L Γ)) := by
  have hd : Pairwise (Function.onFun Disjoint (sector n)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (Eq.trans (show jumps ω = i from hi).symm hj)
  have hu : ⋃ i, sector n i = Set.univ := by
    ext ω; exact ⟨fun _ => trivial,fun _ => Set.mem_iUnion.mpr ⟨jumps ω,rfl⟩⟩
  have ha := hasSum_integral_iUnion (measurable_sector n) hd (masked_integrable V hL hΓ hE).integrableOn
  rw [hu,setIntegral_univ,show loopMaskedReward L V E = E.indicator (fun ω => Real.exp (actionV L V ω)) by rfl,
     integral_indicator hE] at ha
  exact ha.tendsto_sum_nat

#print axioms masked_original_cell
#print axioms masked_original_term_exact
#print axioms masked_original_cap_limit
end Paper3.PhysicalGlue

