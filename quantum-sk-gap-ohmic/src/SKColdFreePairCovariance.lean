module
public import SKColdFreeFourPin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Passive Transfer Marked
open scoped Classical BigOperators
namespace SKCold
open Current

/-- Exact free centered covariance of two products of literal pin spins. -/
def freeTwoPairCov (μ : Measure PathP) (Γ t s u : ℝ) : ℝ :=
  (∫ y,(signP y 0*signP y t)*(signP y s*signP y u) ∂μ)-
    rho Γ |t| *rho Γ |u-s|

theorem freeTwoPairCov_swap (μ : Measure PathP) (Γ t s u : ℝ) :
    freeTwoPairCov μ Γ t s u=freeTwoPairCov μ Γ t u s := by
  unfold freeTwoPairCov
  rw [abs_sub_comm u s]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by ring

private theorem rho_add' (Γ s t : ℝ) : rho Γ (s+t)=rho Γ s*rho Γ t := by
  unfold rho
  rw [mul_add,Real.exp_add]

/-- Free four-pin positivity for all pairs, not just a selected
rectangle. Sorting the four pins pairs the ordered outer gaps. -/
theorem freeTwoPairCov_nonneg {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (ht : 0≤t) (s u : ℝ) :
    0≤freeTwoPairCov μ Γ t s u := by
  suffices h : ∀ s u : ℝ,s≤u → 0≤freeTwoPairCov μ Γ t s u by
    rcases le_total s u with hsu|hus
    · exact h s u hsu
    · rw [freeTwoPairCov_swap]
      exact h u s hus
  intro s u hsu
  refine sub_nonneg.mpr ?_
  rw [abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hsu),←rho_add']
  have key (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
      (hlen : b-a+(d-c)≤t+(u-s))
      (heq : ∀ y : PathP,(signP y a*signP y b)*(signP y c*signP y d)=
        (signP y 0*signP y t)*(signP y s*signP y u)) :
      rho Γ (t+(u-s))≤(∫ y,(signP y 0*signP y t)*(signP y s*signP y u) ∂μ) := by
    rw [←integral_congr_ae (Eventually.of_forall heq),
      freePrior_four_weakly_ordered prior hab hbc hcd,←rho_add']
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlen (by linarith : -2*Γ≤0))
  by_cases hu : u≤0
  · exact key s u 0 t hsu hu ht (by linarith) (fun y=>by ring)
  by_cases hs : t≤s
  · exact key 0 t s u ht hs hsu (by linarith) (fun _=>rfl)
  by_cases hs₀ : s≤0
  · by_cases hut : u≤t
    · exact key s 0 u t hs₀ (le_of_not_ge hu) hut (by linarith) (fun y=>by ring)
    · exact key s 0 t u hs₀ ht (le_of_not_ge hut) (by linarith) (fun y=>by ring)
  · by_cases hut : u≤t
    · exact key 0 s u t (le_of_not_ge hs₀) hsu hut (by linarith) (fun y=>by ring)
    · exact key 0 s t u (le_of_not_ge hs₀) (le_of_not_ge hs) (le_of_not_ge hut)
        (by linarith) (fun y=>by ring)

/-- Fixed intervals for a positive free covariance signal. The interior
pins are separated by at least 1/4 at every lag in [1,2]. -/
def strictLowerRect : Set (ℝ×ℝ) := Icc (1/8) (3/8) ×ˢ Icc (5/8) (7/8)

theorem strictLowerRect_meas : MeasurableSet strictLowerRect :=
  measurableSet_Icc.prod measurableSet_Icc

theorem strictLowerRect_volume : volume strictLowerRect=ENNReal.ofReal (1/16) := by
  change (volume.prod volume) strictLowerRect=_
  rw [strictLowerRect,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ←ENNReal.ofReal_mul (by norm_num : 0≤(3/8:ℝ)-1/8)]
  norm_num

def strictLowerKCov : ℝ := Real.exp (-11)*(1-Real.exp (-1))

theorem strictLowerKCov_range : 0<strictLowerKCov ∧ strictLowerKCov≤1 := by
  unfold strictLowerKCov
  have h : Real.exp (-1)<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨mul_pos (Real.exp_pos _) (sub_pos.mpr h),?_⟩
  exact mul_le_one₀ (Real.exp_le_one_iff.mpr (by norm_num)) (sub_nonneg.mpr h.le)
    (sub_le_self _ (Real.exp_pos _).le)

/-- Uniform strictly positive derivative-density floor on the actual
free-bath interaction, on a fixed interior rectangle, 1≤Γ≤2. -/
theorem freeTwoPairCov_real_rectangle {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ t : ℝ} (prior : RateP Γ μ) (hΓ : Γ∈Icc 1 2) (ht : t∈Icc 1 2)
    {q : ℝ×ℝ} (hq : q∈strictLowerRect) :
    strictLowerKCov≤rho Γ |q.1-q.2| *freeTwoPairCov μ Γ t q.1 q.2 := by
  rcases q with ⟨s,u⟩
  have hs : s∈Icc (1/8:ℝ) (3/8) := hq.1
  have hu : u∈Icc (5/8:ℝ) (7/8) := hq.2
  have ha : 0≤s := by linarith [hs.1]
  have hb : s≤u := by linarith [hs.2,hu.1]
  have hc : u≤t := by linarith [hu.2,ht.1]
  have ht₀ : 0≤t := by linarith [ht.1]
  have hdiff₀ : (1/4:ℝ)≤u-s := by linarith [hu.1,hs.2]
  have hpair : (∫ y,(signP y 0*signP y t)*(signP y s*signP y u) ∂μ)=
      rho Γ (t-(u-s)) := by
    calc
      _ = ∫ y,(signP y 0*signP y s)*(signP y u*signP y t) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y=>by ring)
      _ = _ := by
        rw [freePrior_four_weakly_ordered prior ha hb hc,←rho_add']
        congr 1
        ring
  change _≤rho Γ |s-u| *freeTwoPairCov μ Γ t s u
  rw [freeTwoPairCov,hpair,abs_of_nonneg ht₀,abs_of_nonneg (sub_nonneg.mpr hb),abs_sub_comm s u,
    abs_of_nonneg (sub_nonneg.mpr hb)]
  have he : rho Γ t*rho Γ (u-s)=rho Γ (t-(u-s))*Real.exp (-4*Γ*(u-s)) := by
    unfold rho
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [he]
  have hf : rho Γ (t-(u-s))-rho Γ (t-(u-s))*Real.exp (-4*Γ*(u-s))=
      rho Γ (t-(u-s))*(1-Real.exp (-4*Γ*(u-s))) := by ring
  rw [hf,←mul_assoc,←rho_add',show u-s+(t-(u-s))=t by ring]
  have hrate : 1≤Γ := hΓ.1
  have hrate' : Γ≤2 := hΓ.2
  have ht' : t≤2 := ht.2
  have hx : Γ*t≤4 := by
    calc
      _ ≤ 2*t := mul_le_mul_of_nonneg_right hrate' ht₀
      _ ≤ 4 := by linarith
  have hρ : Real.exp (-11)≤rho Γ t := Real.exp_le_exp.mpr (by linarith)
  have hi : 1≤4*Γ*(u-s) := by
    have h := mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr hb)
    nlinarith
  have hE : Real.exp (-4*Γ*(u-s))≤Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hF : 0≤1-Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  exact mul_le_mul hρ (sub_le_sub_left hE _) hF (Real.exp_pos _).le

end SKCold
end
#print axioms SKCold.freeTwoPairCov_nonneg
#print axioms SKCold.strictLowerRect_volume
#print axioms SKCold.freeTwoPairCov_real_rectangle
