module
public import IU1183Band
import all IU1183WeakStar
import all MeasureGeometry
import all Solution
@[expose] public section
open MeasureTheory Set Function Topology
open scoped ENNReal NNReal Cardinal symmDiff
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 900000
universe u
variable {Ω : Type u} {A B : ConcreteSetAlgebra Ω}
variable {m n : FinitePositiveEventCharge A} {h : A.events ⊆ B.events}

/-- The same extreme law is used in the three topology models. -/
theorem normPoint_bijective : Bijective (normPoint (m := m) (h := h)) := by
  refine ⟨fun x y he => WeakBoundary.ext ?_,normPoint_onto⟩
  exact charge_eq_of_stoneLaw_eq (finite_toSignedMeasure_injective
    (congrArg Subtype.val (congrArg Subtype.val he)))

theorem zero_boundary (m : FinitePositiveEventCharge A)
    (hm : m.value ⟨univ,A.univ_mem⟩ = 0) (h : A.events ⊆ B.events) :
    Nonempty (WeakBoundary m h ≃ₜ Unit) ∧
      ∀ x y : WeakBoundary m h, eventTV x.law y.law = 0 := by
  obtain ⟨ρ,hρ⟩ := chargeExtreme_exists m h
  let x : WeakBoundary m h := ⟨ρ,hρ⟩
  have hz (y : WeakBoundary m h) (E : B.Event) : y.law.value E = 0 :=
    le_antisymm ((y.law.mono (u := E) (v := ⟨univ,B.univ_mem⟩) (subset_univ _)).trans_eq
      ((y.extreme.1 ⟨univ,A.univ_mem⟩).trans hm)) bot_le
  have eq (y z : WeakBoundary m h) : y = z :=
    WeakBoundary.ext (FinitePositiveEventCharge.ext_value fun E => (hz y E).trans (hz z E).symm)
  refine ⟨⟨⟨⟨fun _ => (),fun _ => x,eq x,fun _ => rfl⟩,continuous_const,continuous_const⟩⟩,?_⟩
  intro y z
  have he := normPoint_dist y z
  rw [eq y z,dist_self] at he
  rw [eq y z]
  linarith

private def scaled (c : ℝ≥0) (m : FinitePositiveEventCharge A) : FinitePositiveEventCharge A where
  value E := c * m.value E
  empty := by rw [m.empty,mul_zero]
  finite_univ := ENNReal.mul_ne_top ENNReal.coe_ne_top m.finite_univ
  add_disjoint E F hd := by rw [m.add_disjoint E F hd,mul_add]

private theorem scaled_law (c : ℝ≥0) (m : FinitePositiveEventCharge A) :
    stoneLaw (scaled c m) = c • stoneLaw m := by
  let : (stoneLaw m).Regular := (rawChargeRadon m).2
  let : (stoneLaw (scaled c m)).Regular := (rawChargeRadon (scaled c m)).2
  apply finiteRegular_eq_of_clopen_basis _ _ (rawStoneHat_basis_all_clopens A)
  intro U hU
  obtain ⟨E,rfl⟩ := rawStoneHat_surj_clopen A hU
  rw [Measure.smul_apply,show stoneLaw m _ = _ from rawChargeRadon_hat m E]
  exact rawChargeRadon_hat _ E

private def scaleBoundary {c : ℝ≥0} (hc : 0 < c) (he : scaled c m = n)
    (x : WeakBoundary m h) : WeakBoundary n h := by
  refine ⟨scaled c x.law,ChargeDeterministic.extreme ⟨?_,?_⟩⟩
  · intro E
    rw [← he]
    exact congrArg ((c : ℝ≥0∞) * ·) (x.extreme.1 E)
  · intro E ε hε
    have cp : 0 < (c : ℝ) := hc
    obtain ⟨U,hU⟩ := x.extreme.deterministic.2 E (ε/c) (div_pos hε cp)
    refine ⟨U,?_⟩
    change ((c : ℝ≥0∞) * x.law.value _).toReal < ε
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal,mul_comm]
    exact (lt_div_iff₀ cp).mp hU

private theorem scale_continuous {c : ℝ≥0} (hc : 0 < c) (he : scaled c m = n) :
    Continuous (scaleBoundary (h := h) hc he) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro E
  exact (continuous_const (y := (c : ℝ)) |>.mul
    ((continuous_apply E).comp values_continuous)).congr (fun x => by
      change (c : ℝ) * (x.law.value E).toReal = ((c : ℝ≥0∞) * x.law.value E).toReal
      rw [ENNReal.toReal_mul,ENNReal.coe_toReal])

private theorem scaled_cancel {c : ℝ≥0} (hc : 0 < c) (m : FinitePositiveEventCharge A) :
    scaled c⁻¹ (scaled c m) = m := by
  apply FinitePositiveEventCharge.ext_value
  intro E
  change (↑(c⁻¹) : ℝ≥0∞) * (c * m.value E) = m.value E
  rw [← mul_assoc,← ENNReal.coe_mul,inv_mul_cancel₀ hc.ne',ENNReal.coe_one,one_mul]

private theorem scaled_tv (c : ℝ≥0) (ρ σ : FinitePositiveEventCharge B) :
    eventTV (scaled c ρ) (scaled c σ) = c * eventTV ρ σ := by
  let f (E : B.Event) := |(ρ.value E).toReal - (σ.value E).toReal|
  have hb : BddAbove (range f) := by
    refine ⟨(ρ.value ⟨univ,B.univ_mem⟩).toReal + (σ.value ⟨univ,B.univ_mem⟩).toReal,?_⟩
    rintro _ ⟨E,rfl⟩
    have hr := ENNReal.toReal_mono ρ.finite_univ (ρ.mono (u := E) (subset_univ _))
    have hs := ENNReal.toReal_mono σ.finite_univ (σ.mono (u := E) (subset_univ _))
    unfold f
    rw [abs_le]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := ρ.value E),
      ENNReal.toReal_nonneg (a := σ.value E)]
  have hl := (isLUB_csSup (show (range f).Nonempty from ⟨_,mem_range_self ⟨∅,B.empty_mem⟩⟩) hb).mul_left c.coe_nonneg
  rw [← range_comp] at hl
  have eq (E : B.Event) :
      |((scaled c ρ).value E).toReal - ((scaled c σ).value E).toReal| = (c : ℝ) * f E := by
    change |((c : ℝ≥0∞) * ρ.value E).toReal - ((c : ℝ≥0∞) * σ.value E).toReal| = _
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.coe_toReal,← mul_sub,abs_mul,
      abs_of_nonneg c.coe_nonneg]
  unfold eventTV
  simp_rw [eq]
  exact hl.csSup_eq ⟨_,mem_range_self ⟨∅,B.empty_mem⟩⟩

/-- Normalization on actual extensions multiplies all distances by exactly
the same mass, and preserves the full weak-star topology. -/
theorem probability_normalization (m : FinitePositiveEventCharge A)
    [NullSingletonClass (stoneLaw m)] (h : A.events ⊆ B.events)
    (hm : m.value ⟨univ,A.univ_mem⟩ ≠ 0) :
    let r := (m.value ⟨univ,A.univ_mem⟩).toReal
    ∃ n : FinitePositiveEventCharge A,
      IsProbabilityMeasure (stoneLaw n) ∧ NullSingletonClass (stoneLaw n) ∧
      ∃ e : WeakBoundary n h ≃ₜ WeakBoundary m h,
        (∀ x E, (e x).values E = r * x.values E) ∧
        ∀ x y, eventTV (e x).law (e y).law = r * eventTV x.law y.law := by
  let c := (m.value ⟨univ,A.univ_mem⟩).toNNReal
  have ec : (c : ℝ≥0∞) = m.value ⟨univ,A.univ_mem⟩ := ENNReal.coe_toNNReal m.finite_univ
  have hc : 0 < c := pos_iff_ne_zero.mpr (by
    intro e
    rw [e,ENNReal.coe_zero] at ec
    exact hm ec.symm)
  let n := scaled c⁻¹ m
  have np : IsProbabilityMeasure (stoneLaw n) := by
    apply stoneLaw_prob
    change (↑(c⁻¹) : ℝ≥0∞) * m.value ⟨univ,A.univ_mem⟩ = 1
    rw [← ec,← ENNReal.coe_mul,inv_mul_cancel₀ hc.ne',ENNReal.coe_one]
  have na : NullSingletonClass (stoneLaw n) := by
    unfold n
    rw [scaled_law]
    constructor
    intro x
    rw [Measure.smul_apply,measure_singleton,smul_zero]
  have eq : scaled c n = m := by
    have he := scaled_cancel (inv_pos.mpr hc) m
    rwa [inv_inv] at he
  let f := scaleBoundary (h := h) hc eq
  let g := scaleBoundary (h := h) (inv_pos.mpr hc) (show scaled c⁻¹ m = n from rfl)
  have fg (x : WeakBoundary n h) : g (f x) = x :=
    WeakBoundary.ext (scaled_cancel hc x.law)
  have gf (y : WeakBoundary m h) : f (g y) = y := by
    apply WeakBoundary.ext
    have he := scaled_cancel (inv_pos.mpr hc) y.law
    rw [inv_inv] at he
    exact he
  let e : WeakBoundary n h ≃ₜ WeakBoundary m h :=
    ⟨⟨f,g,fg,gf⟩,scale_continuous hc eq,scale_continuous (inv_pos.mpr hc) rfl⟩
  refine ⟨n,np,na,e,?_,fun x y => scaled_tv c x.law y.law⟩
  intro x E
  change ((c : ℝ≥0∞) * x.law.value E).toReal = (c : ℝ) * (x.law.value E).toReal
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal]

theorem weakStar_finite (m : FinitePositiveEventCharge A)
    [NullSingletonClass (stoneLaw m)] (h : A.events ⊆ B.events)
    (hm : m.value ⟨univ,A.univ_mem⟩ ≠ 0) :
    let r := (m.value ⟨univ,A.univ_mem⟩).toReal
    ∃ n : FinitePositiveEventCharge A,
      IsProbabilityMeasure (stoneLaw n) ∧ NullSingletonClass (stoneLaw n) ∧
      DenselyOrdered (EventMeasureAlgebra (stoneLaw n)) ∧
      ∃ K : Set (B.Event → EventMeasureAlgebra (stoneLaw n)),
        K.Nonempty ∧ IsClosed K ∧ Stable K ∧
        ∃ e : K ≃ₜ WeakBoundary m h,
          (∀ u E, (e u).values E = r * eventMass (u.1 E)) ∧
          ∀ u v, eventTV (e u).law (e v).law = r * eventMass (disagreement u.1 v.1) := by
  obtain ⟨n,hp,hn,e,hv,hd⟩ := probability_normalization m h hm
  obtain ⟨ha,hk,hc,hs,f,hf,ht⟩ := weakStar_forward n h
  exact ⟨n,hp,hn,ha,_,hk,hc,hs,f.trans e,
    fun u E => (hv (f u) E).trans (congrArg (_ * ·) (hf u E)),
    fun u v => (hd (f u) (f v)).trans (congrArg (_ * ·) (ht u v))⟩

#print axioms normPoint_bijective
#print axioms zero_boundary
#print axioms probability_normalization
#print axioms weakStar_finite
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
