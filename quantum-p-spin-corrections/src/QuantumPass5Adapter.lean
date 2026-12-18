module

public import Paper3.NearEnergy
public import QuantumActionCoercivity

@[expose] public section

open MeasureTheory Set Filter InformationTheory
open scoped ENNReal Topology
namespace FiniteOrderHelper.QuantumScore
open JumpVariance
open Paper3.Lap

theorem mu_eq_unitLaw {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    μ β Γ = unitLaw (Paper3.bare β Γ) := by
  have := Paper3.Thermo.bare_fin hβ hΓ
  simp only [μ,unitLaw,Paper3.Thermo.bare_real hβ hΓ]

theorem action_eq_energy (β : ℝ) (p : ℕ) (ν : Measure Paper3.Loop) :
    lawAction β p ν = energyP p β ν := by
  unfold lawAction energyP
  have he : lawCorr ν = corr ν := rfl
  rw [he]
  ring

theorem density_kl {m : Measure Paper3.Loop} [IsProbabilityMeasure m]
    {h : Paper3.Loop → ℝ} (a : Density m h) :
    klDiv (changeLaw m h) m ≠ ⊤ ∧
      (klDiv (changeLaw m h) m).toReal = entropy m h := by
  haveI := a.prob
  have hac : changeLaw m h ≪ m := withDensity_absolutelyContinuous _ _
  have hr : (changeLaw m h).rnDeriv m =ᵐ[m] (fun w => ENNReal.ofReal (h w)) :=
    Measure.rnDeriv_withDensity m a.meas.ennreal_ofReal
  have hlog : llr (changeLaw m h) m =ᵐ[changeLaw m h] (fun w => Real.log (h w)) := by
    filter_upwards [hac.ae_le hr] with w hw
    rw [llr,hw,ENNReal.toReal_ofReal (a.nn w)]
  have hi : Integrable (llr (changeLaw m h) m) (changeLaw m h) := a.log_int.congr hlog.symm
  refine ⟨klDiv_ne_top hac hi,?_⟩
  rw [toReal_klDiv hac hi,probReal_univ,probReal_univ,add_sub_cancel_right,
    integral_congr_ae hlog,a.change]
  rfl

theorem approximate_best {m : Measure Paper3.Loop} [IsProbabilityMeasure m]
    {β : ℝ} {b : ℕ → ℝ} (hb : ∀ p, 0 < b p) (e : ℕ → ℝ) (he : ∀ p, 0 < e p) :
    ∃ H : ℕ → Paper3.Loop → ℝ, ∀ p,
      Density m (H p) ∧ Fits m (changeLaw m (H p)) (b p) ∧
      best m p β (b p) ≤ energyP p β (changeLaw m (H p)) - entropy m (H p) + e p := by
  have th (p : ℕ) : ∃ h, Density m h ∧ Fits m (changeLaw m h) (b p) ∧
      best m p β (b p) ≤ energyP p β (changeLaw m h) - entropy m h + e p := by
    have ht : best m p β (b p) - e p < best m p β (b p) := sub_lt_self _ (he p)
    obtain ⟨_,⟨h,a,hf,rfl⟩,hq⟩ := exists_lt_of_lt_csSup ⟨_,baseline m p β (hb p)⟩ ht
    exact ⟨h,a,hf,by linarith only [hq]⟩
  choose H h using th
  exact ⟨H,h⟩

theorem free_le_best {m : Measure Paper3.Loop} [IsProbabilityMeasure m]
    (p : ℕ) (β : ℝ) {r : ℝ} (hr : 0 < r) :
    lawAction β p m ≤ best m p β r := by
  rw [action_eq_energy]
  exact le_csSup (score_bound m p β r) (baseline m p β hr)

theorem trial_le_best {m : Measure Paper3.Loop} [IsProbabilityMeasure m]
    (p : ℕ) (β : ℝ) (r : ℝ) {h : Paper3.Loop → ℝ}
    (a : Density m h) (hf : Fits m (changeLaw m h) r) :
    lawAction β p (changeLaw m h) - (klDiv (changeLaw m h) m).toReal ≤ best m p β r := by
  rw [action_eq_energy,(density_kl a).2]
  exact le_csSup (score_bound m p β r) ⟨h,a,hf,rfl⟩

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.mu_eq_unitLaw
#print axioms FiniteOrderHelper.QuantumScore.action_eq_energy
#print axioms FiniteOrderHelper.QuantumScore.density_kl
#print axioms FiniteOrderHelper.QuantumScore.approximate_best
