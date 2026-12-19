module

public import UnfrozenSup

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Paper3.UnfrozenUpper
attribute [local irreducible] dprob mprob rprob actProb
set_option maxHeartbeats 200000

theorem pair_integral {ν : Measure Paper3.Loop} [IsProbabilityMeasure ν] (s t : ℝ) :
    (∫ w, Paper3.Thermo.pair w (s,t) ∂ν) = 1-2*dprob ν s t := by
  have he (w : Paper3.Loop) : Paper3.Thermo.pair w (s,t) = 1-2*disbit w s t := by
    unfold Paper3.Thermo.pair Paper3.Thermo.pm disbit
    cases Paper3.value w s <;> cases Paper3.value w t <;> norm_num
  simp_rw [he]
  rw [integral_sub (integrable_const _) ((disbit_integrable (s:=s) (t:=t) ν).const_mul _),
    integral_const_mul]
  simp [dprob]

theorem centered_pair_score {L : ℝ} (hL : 0<L) (p : ℕ)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) :
    (∫ z, (∫ w, Paper3.Thermo.pair w z ∂ν)^p ∂Paper3.Thermo.area L)/4-L^2/4 =
      -fullLoss L p ν := by
  let μ := clockMeasure L
  have hD : Measurable (fun z : ℝ×ℝ => dprob ν z.1 z.2) := dprob_meas ν
  have hF : Measurable (fun z : ℝ×ℝ => powerLoss p (dprob ν z.1 z.2)) :=
    powerCompose_meas hD p
  have hf : Integrable (fun z : ℝ×ℝ => powerLoss p (dprob ν z.1 z.2)) (μ.prod μ) := by
    refine integrable_bit_general (μ:=μ.prod μ) hF ?_
    intro z
    have h := (prob_bounds hL ν z.1 z.2).2.1
    exact ⟨powerLoss_nonneg h.1 (h.2.trans hα), powerLoss_le_one (h.2.trans hα)⟩
  have he (z : ℝ×ℝ) : (∫ w,Paper3.Thermo.pair w z ∂ν)^p = 1-powerLoss p (dprob ν z.1 z.2) := by
    rcases z with ⟨s,t⟩
    rw [pair_integral]
    simp [powerLoss]
  have hm : (μ.prod μ).real univ=L^2 := by
    rw [Measure.real,← Set.univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]
    change μ.real univ*μ.real univ=L^2
    rw [clock_length hL.le]
    ring
  simp_rw [he]
  change (∫ z, (1-powerLoss p (dprob ν z.1 z.2)) ∂μ.prod μ)/4-_ = _
  rw [integral_sub (integrable_const _) hf,integral_const,smul_eq_mul,mul_one,hm,integral_prod_symm _ hf]
  unfold fullLoss lossRow
  ring

/-- Exactly the one-replica shifted score on majority-shaped paths
    for the unnormalized finite reference m. The original Pro
    restricted-Sanov theorem supplies this variational expression. -/
def shapeScore (L : ℝ) (p : ℕ) (m : Measure Paper3.Loop) (g : Paper3.Loop → ℝ) :=
  (∫ z, (∫ w, g w * Paper3.Thermo.pair w z ∂m)^p ∂Paper3.Thermo.area L)/4 -
    logEntropy m g - L^2/4

def shapeValues (L Γ : ℝ) (p : ℕ) (shape : Paper3.Loop → Paper3.Loop) (d : ℝ) : Set ℝ :=
  let m := (Paper3.bare L Γ).map shape
  {v | ∃ g : Paper3.Loop → ℝ,
    Measurable g ∧ (∀ w,0≤g w) ∧ Integrable g m ∧ (∫ w,g w ∂m)=1 ∧
    Integrable (fun w=>g w*Real.log (g w)) m ∧
    (∫ w,g w*activeLoop w ∂m)<d ∧ v=shapeScore L p m g}

theorem shapeValues_le {L Γ d : ℝ} (hL : 0<L) (hd : d≤1/2)
    {shape : Paper3.Loop → Paper3.Loop} (hs : Measurable shape)
    (hpair : ∀ w z, Paper3.Thermo.pair (shape w) z=Paper3.Thermo.pair w z)
    (hact : ∀ w, activeLoop (shape w)=activeLoop w) (p : ℕ) :
    shapeValues L Γ p shape d ⊆ scoreValues L Γ p d := by
  intro v hv
  obtain ⟨g,hgm,hg0,hgI,hg1,hgE,hgA,rfl⟩ := hv
  obtain ⟨f,hf,hent⟩ := shape_density_pullback hs g hgm hg0 hgI hg1 hgE
  have hact_eq : (∫ w,g w*activeLoop w ∂(Paper3.bare L Γ).map shape)=actProb f.law := by
    have hm : Measurable (fun w=>g w*activeLoop w) := hgm.mul activeLoop_meas
    rw [integral_map hs.aemeasurable hm.aestronglyMeasurable,actProb,f.expect]
    simp_rw [hf,Function.comp_apply,hact]
  have hhα : actProb f.law<d := hact_eq.symm ▸ hgA
  refine ⟨f,hhα,?_⟩
  have hpair_eq (z : ℝ×ℝ) :
      (∫ w,g w*Paper3.Thermo.pair w z ∂(Paper3.bare L Γ).map shape)
        = ∫ w,Paper3.Thermo.pair w z ∂f.law := by
    have hp : Measurable (fun w=>Paper3.Thermo.pair w z) :=
      Paper3.Thermo.pair_meas.comp (f := fun w : Paper3.Loop => (w, z)) (measurable_id.prodMk measurable_const)
    have hm : Measurable (fun w=>g w*Paper3.Thermo.pair w z) := hgm.mul hp
    rw [integral_map hs.aemeasurable hm.aestronglyMeasurable,f.expect]
    simp_rw [hf,Function.comp_apply,hpair]
  unfold shapeScore LoopDensity.score
  simp_rw [hpair_eq]
  linarith [centered_pair_score hL p f.law (hhα.le.trans hd)]

/-- This is the exact final use of a restricted quenched
    Laplace/annealing proof: its shifted variational values fit the
    original-majority-reference formula, and nothing about that proof
    is reproved here. The limits Φ± can be treated separately with the
    same eventual identification, so no odd-order existence shortcut. -/
theorem source_unfrozen_upper {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (shape : Paper3.Loop → Paper3.Loop) (hs : Measurable shape)
    (hpair : ∀ w z, Paper3.Thermo.pair (shape w) z=Paper3.Thermo.pair w z)
    (hact : ∀ w, activeLoop (shape w)=activeLoop w)
    (d Φ : ℕ → ℝ) (hd : ∀ p, 0<d p) (hd0 : Tendsto d atTop (𝓝 0))
    (hex : ∀ᶠ p : ℕ in atTop, (shapeValues L Γ p shape (d p)).Nonempty)
    (hLaplace : ∀ᶠ p : ℕ in atTop, Φ p≤L^2/4+sSup (shapeValues L Γ p shape (d p))) :
    ∀ eps : ℝ,0<eps → ∀ᶠ p : ℕ in atTop, (p:ℝ)*(Φ p-L^2/4)≤Γ^2+eps := by
  intro eps he
  filter_upwards [scoreSup_coefficient hL hΓ d hd hd0 eps he,hex,hLaplace,
    hd0.eventually_lt_const (show 0<(1:ℝ)/2 by norm_num)] with p htop hn hL' hdp
  have hsub := shapeValues_le (Γ:=Γ) hL hdp.le hs hpair hact p
  have hb := scoreValues_bddAbove hL hΓ hdp.le p
  have hsup : sSup (shapeValues L Γ p shape (d p)) ≤ sSup (scoreValues L Γ p (d p)) :=
    csSup_le hn (fun _ hv => le_csSup hb (hsub hv))
  have h' : Φ p-L^2/4≤sSup (shapeValues L Γ p shape (d p)) := by linarith
  exact (mul_le_mul_of_nonneg_left (h'.trans hsup) (Nat.cast_nonneg p)).trans htop

end Paper3.UnfrozenUpper
