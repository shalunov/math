module

public import SKR102OriginalFiniteScalarAggregate
import all SKR102OriginalFiniteScalarSlabWords
public import SKR102FiniteSlabPartitionIdentity

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset Micro WardSpectral
open scoped ENNReal RealInnerProductSpace lp Classical BigOperators

namespace SK
open PhysicalRenewal.Mehl
variable {I : Type*} [Fintype I]

open Lean in
macro "scalarFoldPrivate " f:ident : term =>
  pure (mkIdent (((Lean.Name.num `_private.SKR102OriginalFiniteScalarSlabWords 0) ++ `SK) ++ f.getId))

/-- The distinguished calibrated oscillator retains the same linear
multiplier on both slabs of a static full-temperature comparison.
The static auxiliary modes keep both of their original couplings. -/
theorem r102_finite_static_auxiliaries_static_slab_mark
    {β a w : ℝ} (hβ : 0<β) (ha : 0<a) (hw : 0<w)
    (b ε : ℝ) (A W : I→ℝ) (hA : ∀i,0<A i) (hW : ∀i,0<W i) (k : Fin 2) :
    r102ReplicatedSlabRawMark β (β*b) (r102SlabCalibratedFrequency w W)
      (r102SlabCalibratedCoupling β a w A W) (r102SlabCalibratedMultiplier b ε k)
      (r102SlabCalibratedMultiplier b ε k) =ᵐ[clock2]
      (r102SlabStaticMark hβ (∑ i,A i • probeMark hβ (W i)) a w b ε k : Kern) := by
  let r := r102SlabCouplingFactor b ε k
  let Q := a • probeMark hβ w
  let S (i : I) := A i • probeMark hβ (W i)
  have eMark : r102SlabStaticMark hβ (∑ i,S i) a w b ε k=(∑ i,S i)+r^2 • Q := by
    unfold r102SlabStaticMark Q r
    rw [smul_smul,mul_comm (a:=r102SlabCouplingFactor b ε k ^ 2)]
  rw [eMark]
  have rNo : r102SlabCalibratedMultiplier (I:=I) b ε k none=r := by
    change 1+ε*r102IntervalSlabValues 0 b k=r
    unfold r r102SlabCouplingFactor r102IntervalSlabValues
    by_cases hk : k=0 <;> simp [hk]
  have no (t : ℝ) : r102SlabModeMultiplier (β*b) (r102SlabCalibratedMultiplier (I:=I) b ε k)
      (r102SlabCalibratedMultiplier b ε k) none t=r := by
    simp [r102SlabModeMultiplier,rNo]
  have em (i : I) (t : ℝ) : r102SlabModeMultiplier (β*b) (r102SlabCalibratedMultiplier b ε k)
      (r102SlabCalibratedMultiplier b ε k) (some i) t=1 := by
    simp [r102SlabModeMultiplier,r102SlabCalibratedMultiplier]
  have sA (i : I) := r102_physical_probe_mark_ae hβ (hA i) (hW i)
  filter_upwards [Filter.eventually_all.mpr sA,r102_physical_probe_mark_ae hβ ha hw,
    Lp.coeFn_smul (r^2) Q,Lp.coeFn_finsetSum (Finset.univ : Finset I) S,
    Lp.coeFn_add (∑ i,S i) (r^2 • Q)] with v vA vQ vq vs va
  unfold r102ReplicatedSlabRawMark
  rw [Fintype.sum_option]
  rw [va]
  change _=(∑ i,S i) v+(r^2 • Q : Kern) v
  rw [vs,vq]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [em,no,one_mul,r102SlabCalibratedFrequency,r102SlabCalibratedCoupling,
    show β*v.2-β*v.1=-(β*v.1-β*v.2) by ring,(scalarFoldPrivate r102_calibrated_mode_lag) _ _ _ _ hβ]
  have Aeq : ∑ i : I,β^2/2 * r102ProbeBath β (A i) (W i) (β*v.1-β*v.2) =
        ∑ i,S i v := Finset.sum_congr rfl fun i _=>vA i
  rw [Aeq,←show _=Q v from vQ]
  ring

omit [Fintype I] in
theorem r102_calibrated_mode_frequency_pos {w : ℝ} (hw : 0<w) {W : I→ℝ}
    (hW : ∀i,0<W i) : ∀ j,0<r102SlabCalibratedFrequency w W j := by
  intro j
  cases j with
  | none=>exact hw
  | some i=>exact hW i

/-- Exact original scalar occupation-word expansion for a specified
pair of the two fixed physical couplings, at total time β. For k=l it
splits a full-temperature static word at the same deterministic cut;
it does not shorten that partition to βb or β(1-b). -/
def r102CalibratedFullSlabScalarSum {N : ℕ} (hN : 0<N) {β b : ℝ}
    (hβ : 0<β) (h0 : 0<b) (h1 : b<1) (Γ a w ε : ℝ) (hw : 0<w)
    (A W : I→ℝ) (hW : ∀i,0<W i)
    (U : FiniteBathFock (Fin N×Option I) ≃ₗᵢ[ℝ] FiniteBathSpatial (Fin N×Option I))
    (G : Sample N) (k l : Fin 2) : ℝ≥0∞ :=
  r102ClosedTwoSlabScalarSum Γ β (β*b)
    (r102ReplicatedOriginalTwoSlabWord hN (mul_pos hβ h0)
      (show β*b<β by simpa only [mul_one] using mul_lt_mul_of_pos_left h1 hβ)
      (r102_calibrated_mode_frequency_pos hw hW) U (r102SlabCalibratedCoupling β a w A W)
      (r102SlabCalibratedMultiplier b ε k) (r102SlabCalibratedMultiplier b ε l) G)

/-- Read back the literal labeled scalar sum in ℝ. Finite SK marked
volume and the whole-circle free scalar provide exact normalization. -/
theorem r102_calibrated_full_slab_scalar_real {N : ℕ} (hN : 0<N)
    {Γ β b a w ε : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (h0 : 0<b) (h1 : b<1)
    (hw : 0<w) (A W : I→ℝ) (hW : ∀i,0<W i)
    (U : FiniteBathFock (Fin N×Option I) ≃ₗᵢ[ℝ] FiniteBathSpatial (Fin N×Option I))
    (G : Sample N) (k l : Fin 2) {K : Kern}
    (hK : r102ReplicatedSlabRawMark β (β*b) (r102SlabCalibratedFrequency w W)
      (r102SlabCalibratedCoupling β a w A W) (r102SlabCalibratedMultiplier b ε k)
      (r102SlabCalibratedMultiplier b ε l) =ᵐ[clock2] K) :
    (r102CalibratedFullSlabScalarSum hN hβ h0 h1 Γ a w ε hw A W hW U G k l).toReal =
      r102CommonSlabSpinBathZfree (N:=N) Γ β (r102SlabCalibratedFrequency w W)*
        volumeZ Γ β 1 0 K G := by
  have h := r102_original_summed_two_slab_scalar_words hN hΓ (mul_pos hβ h0)
    (show β*b<β by simpa only [mul_one] using mul_lt_mul_of_pos_left h1 hβ)
    (r102_calibrated_mode_frequency_pos hw hW) U (r102SlabCalibratedCoupling β a w A W)
    (r102SlabCalibratedMultiplier b ε k) (r102SlabCalibratedMultiplier b ε l) hK G
  have hp : 0<r102CommonSlabSpinBathZfree (N:=N) Γ β (r102SlabCalibratedFrequency w W) :=
    mul_pos (partition_pos (basis (0 : Cube N→ℝ) Γ) β)
      (originalCommonRingNormalizer_pos
        (fun j : Fin N×Option I=>r102_calibrated_mode_frequency_pos hw hW j.2) hβ)
  have e := congrArg ENNReal.toReal h.symm
  rw [ENNReal.toReal_ofReal (mul_nonneg hp.le (volume_pos hΓ hβ 1 0 K G).le)] at e
  exact e

/-- Precisely the missing operator input, as three per-sample scalar
equalities. The first is ordered left/right, the next two are each
the same full-β comparison trace, split twice with equal coupling.
This is a premise on the actual frames, not a model axiom. -/
def R102OriginalCalibratedSpectralScalarExpansion {N : ℕ} (hN : 0<N)
    {β b : ℝ} (hβ : 0<β) (h0 : 0<b) (h1 : b<1)
    (Γ a w ε : ℝ) (hw : 0<w) (A W : I→ℝ) (hW : ∀i,0<W i)
    (U : FiniteBathFock (Fin N×Option I) ≃ₗᵢ[ℝ] FiniteBathSpatial (Fin N×Option I))
    (G : Sample N) (s : R102OriginalSlabFrames N (Fin N×Option I) β b) : Prop :=
  let Q := r102CalibratedFullSlabScalarSum hN hβ h0 h1 Γ a w ε hw A W hW U G
  s.orderedTrace hβ ⟨h0.le,h1.le⟩=(Q 0 1).toReal ∧
    s.leftPartition=(Q 0 0).toReal ∧ s.rightPartition=(Q 1 1).toReal

/-- Assemble the three exact original finite partitions with the
same free spin×oscillator partition and the same disorder sample.
Only the operator-to-labeled-scalar expansion remains a premise. -/
theorem r102_original_finite_slab_partition_identity_of_scalar_expansions
    {N : ℕ} (hN : 0<N) {Γ β b a w ε : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (h0 : 0<b) (h1 : b<1) (ha : 0<a) (hw : 0<w)
    (A W : I→ℝ) (hA : ∀i,0<A i) (hW : ∀i,0<W i)
    (U : FiniteBathFock (Fin N×Option I) ≃ₗᵢ[ℝ] FiniteBathSpatial (Fin N×Option I))
    (G : Sample N) (s : R102OriginalSlabFrames N (Fin N×Option I) β b)
    (expand : R102OriginalCalibratedSpectralScalarExpansion hN hβ h0 h1 Γ a w ε hw A W hW U G s) :
    R102OriginalFiniteSlabPartitionIdentity (Γ:=Γ) hβ ⟨h0.le,h1.le⟩
      (∑ i,A i • probeMark hβ (W i)) a w ε G s := by
  let C := r102CommonSlabSpinBathZfree (N:=N) Γ β (r102SlabCalibratedFrequency w W)
  have hC : 0<C :=
    mul_pos (partition_pos (basis (0 : Cube N→ℝ) Γ) β)
      (originalCommonRingNormalizer_pos
        (fun j : Fin N×Option I=>r102_calibrated_mode_frequency_pos hw hW j.2) hβ)
  obtain ⟨hM,hL,hR⟩ := expand
  have eM := r102_calibrated_full_slab_scalar_real hN hΓ hβ h0 h1 hw A W hW U G 0 1
    (r102_finite_static_auxiliaries_two_slab_mark hβ ha hw b ε A W hA hW)
  have eS (k : Fin 2) := r102_calibrated_full_slab_scalar_real hN hΓ hβ h0 h1 hw A W hW U G k k
    (r102_finite_static_auxiliaries_static_slab_mark hβ ha hw b ε A W hA hW k)
  exact ⟨C,hC,hM.trans eM,hL.trans (eS 0),hR.trans (eS 1)⟩

end SK

#print axioms SK.r102_finite_static_auxiliaries_static_slab_mark
#print axioms SK.r102_calibrated_full_slab_scalar_real
#print axioms SK.r102_original_finite_slab_partition_identity_of_scalar_expansions
