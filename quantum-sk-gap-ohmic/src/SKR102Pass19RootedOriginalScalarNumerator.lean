module

public import SKAnchored19
public import SKMarkedLaw

@[expose] public section


noncomputable section
open Micro Set MeasureTheory Filter Finset WardSpectral
open SK.Next17 SK.PhysicalRenewal.Mehl SK.Slab18
open scoped ENNReal Classical InnerProductSpace BigOperators
namespace SK.Slab19

variable {n m : ℕ} {β s : ℝ}

/-- The tagged original scalar numerator, keeping the values of both
tags on the one joined history; no operator-trace or independence input. -/
def rootedOriginalScalarNumerator (hn : 0<n) (Γ : ℝ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (A B : Cube n→ℝ) : ℝ≥0∞ :=
  r102ClosedTwoSlabScalarSum Γ β s (fun p q x l k z=>
    let H := r102TwoSlabJoinedRecord s x l k z
    ENNReal.ofReal (A (spinPath H 0)*B (spinPath H s)) *
      r102ReplicatedOriginalTwoSlabWord hn hs ht hw U (force β a w)
        (amp m c) (amp m r) G p q x l k z)

/-- Calibrated raw marked scalar numerator, with the literal same-G
weight and exactly the common free factor of the untagged partition.
The pair of actual rooted reads stays inside the original free-loop
integral. The row-tag lane only has to identify the two reads on its
strict product calendars, independently of this normalization. -/
theorem rooted_original_scalar_numerator_mass (hn : 0<n) {Γ : ℝ} (hΓ : 0≤Γ)
    (hs : 0<s) (ht : s<β) (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m)) (c r : ℝ)
    {K : Kern} (hK : r102ReplicatedSlabRawMark β s w (force β a w)
      (amp m c) (amp m r) =ᵐ[clock2] K)
    (A B : Cube n→ℝ) :
    rootedOriginalScalarNumerator hn Γ hs ht G a w hw U c r A B =
      ENNReal.ofReal (freeFactor n Γ β w) *
        ∫⁻ H,ENNReal.ofReal (A (spinPath H 0)*B (spinPath H s)) *
          ENNReal.ofReal (pathWeight β 1 0 K G H) ∂freeLoops n Γ β := by
  let O := originalCommonRingNormalizer (fun j : Fin n × Fin (m+1)=>w j.2) β
  let Z := partition (basis (0 : Cube n→ℝ) Γ) β
  let W (H : History n) := ENNReal.ofReal (A (spinPath H 0)*B (spinPath H s)) *
    ENNReal.ofReal (pathWeight β 1 0 K G H)
  let V := fun p q x l k z=>
    let H := r102TwoSlabJoinedRecord s x l k z
    ENNReal.ofReal (A (spinPath H 0)*B (spinPath H s)) *
      r102ReplicatedOriginalTwoSlabWord hn hs ht hw U (force β a w)
        (amp m c) (amp m r) G p q x l k z
  have hZ : 0<Z := partition_pos (basis (0 : Cube n→ℝ) Γ) β
  have hO : 0<O := originalCommonRingNormalizer_pos (fun j : Fin n×Fin (m+1)=>hw j.2) (hs.trans ht)
  have mP (t : ℝ) : Measurable (fun H : History n=>spinPath H t) :=
    (measurable_pi_apply t).comp spin_meas
  have md : Measurable (pathWeight β 1 0 K G) :=
    Measurable.of_uncurry_left (weight_joint n β 1 0 K) (x:=G)
  have mW : Measurable W :=
    ((((measurable_of_finite A).comp (mP 0)).mul ((measurable_of_finite B).comp (mP s))).ennreal_ofReal).mul
      md.ennreal_ofReal
  have key : ∀ p q x l k, ∀ᵐ z ∂r102TwoSlabAbsoluteMeasure p q β s,
      ENNReal.ofReal O*W (r102TwoSlabJoinedRecord s x l k z)=V p q x l k z := by
    intro p q x l k
    filter_upwards [r102_scalar_product_calendar_ae (p:=p) (q:=q) β s] with z hz
    dsimp only [W,V,r102ReplicatedOriginalTwoSlabWord]
    rw [r102_original_two_slab_word_weight hn hs ht hw U (force β a w)
      (amp m c) (amp m r) hK G x l k z hz.1 hz.2,ENNReal.ofReal_mul hO.le]
    ac_rfl
  have e := r102_scalar_cut_of_ae hΓ hs.le ht.le (fun H=>ENNReal.ofReal O*W H)
    (measurable_const.mul mW) V key
  change r102ClosedTwoSlabScalarSum Γ β s V =
    ENNReal.ofReal (freeFactor n Γ β w)*(∫⁻ H,W H ∂freeLoops n Γ β)
  have f : Z*O=freeFactor n Γ β w := common_prefactor n Γ β w
  rw [←f,ENNReal.ofReal_mul hZ.le,mul_assoc,←lintegral_const_mul _ mW,e,
    ←mul_assoc,←ENNReal.ofReal_mul hZ.le,mul_inv_cancel₀ hZ.ne',ENNReal.ofReal_one,one_mul]

/-- Exact normalized fixed-G Gibbs quotient of the same tagged original
scalar numerator. An operator client substitutes its checked rooted word
identity and its same-frame untagged denominator; this result adds neither
such an identity nor a bound to the model. -/
theorem rooted_original_scalar_numerator_quotient (hn : 0<n) {Γ : ℝ} (hΓ : 0≤Γ)
    (hs : 0<s) (ht : s<β) (G : Sample n) (a w : Fin (m+1)→ℝ) (hw : ∀j,0<w j)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m)) (c r : ℝ)
    {K : Kern} (hK : r102ReplicatedSlabRawMark β s w (force β a w)
      (amp m c) (amp m r) =ᵐ[clock2] K)
    (A B : Cube n→ℝ) (hA : ∀x,0≤A x) (hB : ∀x,0≤B x) :
    (∫ H,A (spinPath H 0)*B (spinPath H s) ∂tiltedPathLaw Γ β K G) =
      (rootedOriginalScalarNumerator hn Γ hs ht G a w hw U c r A B).toReal /
        (freeFactor n Γ β w * volumeZ Γ β 1 0 K G) := by
  let f (H : History n) := A (spinPath H 0)*B (spinPath H s)
  let d := pathWeight β 1 0 K G
  let C := freeFactor n Γ β w
  let V := volumeZ Γ β 1 0 K G
  have hb := hs.trans ht
  have mP (t : ℝ) : Measurable (fun H : History n=>spinPath H t) :=
    (measurable_pi_apply t).comp spin_meas
  have mf : Measurable f := ((measurable_of_finite A).comp (mP 0)).mul
    ((measurable_of_finite B).comp (mP s))
  have md : Measurable d := Measurable.of_uncurry_left (weight_joint n β 1 0 K) (x:=G)
  have hd (H : History n) : 0≤d H := (Real.exp_pos _).le
  have hF (H : History n) : 0≤f H := mul_nonneg (hA _) (hB _)
  have hC : 0<C := by
    dsimp only [C]
    rw [←common_prefactor]
    exact mul_pos (partition_pos (basis (0 : Cube n→ℝ) Γ) β)
      (originalCommonRingNormalizer_pos (fun j : Mode n m=>hw j.2) hb)
  have den : 0<V := volume_pos hΓ hb 1 0 K G
  have hdens : (∫ H,f H ∂tiltedPathLaw Γ β K G)=
      (∫⁻ H,ENNReal.ofReal (f H)*ENNReal.ofReal (d H) ∂freeLoops n Γ β).toReal/V := by
    rw [tiltedPathLaw,integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul md.ennreal_ofReal
        (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top),
      ENNReal.toReal_ofReal (inv_nonneg.mpr den.le),smul_eq_mul,div_eq_inv_mul]
    congr 1
    simp_rw [ENNReal.toReal_ofReal (hd _),smul_eq_mul]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun H=>mul_nonneg (hd H) (hF H)) (md.mul mf).aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_mul (hd _),mul_comm (ENNReal.ofReal (d _))]
  have mass := rooted_original_scalar_numerator_mass hn hΓ hs ht G a w hw U c r hK A B
  change (∫ H,f H ∂tiltedPathLaw Γ β K G) =
    (rootedOriginalScalarNumerator hn Γ hs ht G a w hw U c r A B).toReal/(C*V)
  rw [hdens,mass,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,mul_div_mul_left _ _ hC.ne']

end SK.Slab19

#print axioms SK.Slab19.rooted_original_scalar_numerator_mass
#print axioms SK.Slab19.rooted_original_scalar_numerator_quotient
