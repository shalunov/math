module

public import SKCloneOriginalCalendarSwap
public import SKR102ActualMarkedMidpointReflection

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal Classical
namespace SK
set_option maxHeartbeats 800000

def r102Subcalendar {n : ℕ} {S U : Finset ℝ} (h : S⊆U) (x : HalfPins U n) : HalfPins S n :=
  fun j=>x ⟨j.val,h j.property⟩

theorem r102_original_weighted_finite_calendar_swap {n : ℕ} {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (g : Sample n) {S U : Finset ℝ} (hSU : S⊆U)
    (hU : ∀ t∈U,t∈Icc 0 (β/2)) (A : HalfPins U n→HalfPins U n→ℝ)
    (hA : ∀ x y,A x y=A y x) (x y : HalfPins S n) :
    (∫ p,A (forwardRead U p) (reflectRead U β p)*r102ReflectionAtom S β x y p
      ∂gibbsLoops (energy g) Γ β)=
    ∫ p,A (forwardRead U p) (reflectRead U β p)*r102ReflectionAtom S β y x p
      ∂gibbsLoops (energy g) Γ β := by
  let F (v w : HalfPins U n) :=
    A v w*(if r102Subcalendar hSU v=x ∧ r102Subcalendar hSU w=y then 1 else 0)
  have hSwap := r102_original_finite_calendar_swap hg hb g hU F
  have he (p : History n) : F (forwardRead U p) (reflectRead U β p) =
      A (forwardRead U p) (reflectRead U β p)*r102ReflectionAtom S β x y p := rfl
  have hr (p : History n) : F (reflectRead U β p) (forwardRead U p) =
      A (forwardRead U p) (reflectRead U β p)*r102ReflectionAtom S β y x p := by
    change A (reflectRead U β p) (forwardRead U p)*
      (if reflectRead S β p=x ∧ forwardRead S p=y then 1 else 0)=_
    rw [hA (reflectRead U β p) (forwardRead U p)]
    simp only [r102ReflectionAtom,and_comm]
  simpa only [he,hr] using hSwap

theorem r102_original_marked_symmetry_of_weight_limits {n : ℕ} {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (K : Kern) (g : Sample n) {S : Finset ℝ}
    (W : ℕ→History n→ℝ) (tW : ∀ k,Tame (W k))
    (hW : ∀ k,∃ U : Finset ℝ, S⊆U ∧ (∀ t∈U,t∈Icc 0 (β/2)) ∧
      ∃ A : HalfPins U n→HalfPins U n→ℝ, (∀ x y,A x y=A y x) ∧
        ∀ p,W k p=A (forwardRead U p) (reflectRead U β p))
    {M : ℝ} (bW : ∀ k p,|W k p|≤M)
    (lim : ∀ᵐ p ∂gibbsLoops (energy g) Γ β,
      Tendsto (fun k=>W k p) atTop (𝓝 (Real.exp (localMark β K p))))
    (x y : HalfPins S n) :
    r102ReflectionMatrix S β (clonePanelMarked Γ β 0 K g) x y =
      r102ReflectionMatrix S β (clonePanelMarked Γ β 0 K g) y x := by
  let ν := gibbsLoops (energy g) Γ β
  have hp : IsProbabilityMeasure ν := gibbs_probability (energy g) hg hb.le
  let B (x y : HalfPins S n) := r102ReflectionAtom S β x y
  have hLim (x y : HalfPins S n) :
      Tendsto (fun k=>∫ p,W k p*B x y p ∂ν)
        atTop (𝓝 (∫ p,Real.exp (localMark β K p)*B x y p ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
    · exact Eventually.of_forall fun k=>((tW k).1.aestronglyMeasurable.mul
        (r102_reflection_atom_int ν S β x y).aestronglyMeasurable)
    · refine Eventually.of_forall fun k=>Eventually.of_forall fun p=>?_
      rw [Real.norm_eq_abs,abs_mul]
      have h₁ : |B x y p|≤1 := by dsimp only [B,r102ReflectionAtom]; split <;> simp
      exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans (by simpa using bW k p)
    · exact integrable_const _
    · exact lim.mono fun p h=>h.mul_const (B x y p)
  have hEq : (∫ p,Real.exp (localMark β K p)*B x y p ∂ν) =
       ∫ p,Real.exp (localMark β K p)*B y x p ∂ν := by
    apply tendsto_nhds_unique (hLim x y)
    apply (hLim y x).congr'
    apply Eventually.of_forall
    intro k
    obtain ⟨U,hS,hU,A,hA,h⟩ := hW k
    simp_rw [h]
    exact (r102_original_weighted_finite_calendar_swap hg hb g hS hU A hA x y).symm
  have hm (x y : HalfPins S n) :
      r102ReflectionMatrix S β (clonePanelMarked Γ β 0 K g) x y =
        ((ENNReal.ofReal ((volumeZ Γ β 1 0 K g)⁻¹ *
          (Micro.partition (Micro.basis (energy g) Γ) β /
            Micro.partition (Micro.basis (0 : Cube n→ℝ) Γ) β))).toReal) *
          ∫ p,Real.exp (localMark β K p)*B x y p ∂ν := by
    change (∫ p,B x y p ∂tiltedPathLaw Γ β K g)=_
    rw [r102_marked_law_from_original_gibbs hg hb K g,integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul
        ((local_tilt_tame β K n).1.exp.ennreal_ofReal) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,ν]
  rw [hm x y,hm y x,hEq]

end SK
#print axioms SK.r102_original_marked_symmetry_of_weight_limits
