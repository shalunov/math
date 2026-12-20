module

public import SKR102FixedGenericSlabNormalization

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open PhysicalRenewal.Mehl

/-- Typed data for the two actual full occupation-space slab spectra.
This is not an assumed Hölder/pressure comparison. Pro supplies these
frames for the two untruncated spin-plus-finite-bath Hamiltonians. -/
structure R102OriginalSlabFrames (n : ℕ) (J : Type*) (β b : ℝ) where
  left : HilbertBasis (R102SpinOccupation n J) ℝ (R102SpinBath n J)
  right : HilbertBasis (R102SpinOccupation n J) ℝ (R102SpinBath n J)
  eLeft : R102SpinOccupation n J → ℝ
  eRight : R102SpinOccupation n J → ℝ
  CLeft : ℝ
  CRight : ℝ
  boundLeft : ∀ p,-CLeft≤eLeft p
  boundRight : ∀ p,-CRight≤eRight p
  sumLeft : Summable (r102SlabEigenWeight eLeft β)
  sumRight : Summable (r102SlabEigenWeight eRight β)
  posLeft : 0<∑' p,r102SlabEigenWeight eLeft β p
  posRight : 0<∑' p,r102SlabEigenWeight eRight β p
  doubleLeft : Summable (r102SlabEigenWeight eLeft (β*b+β*b))
  doubleRight : Summable (r102SlabEigenWeight eRight ((β-β*b)+(β-β*b)))

def R102OriginalSlabFrames.leftPartition {n : ℕ} {J : Type*} {β b : ℝ}
    (s : R102OriginalSlabFrames n J β b) : ℝ :=
  ∑' p,r102SlabEigenWeight s.eLeft β p

def R102OriginalSlabFrames.rightPartition {n : ℕ} {J : Type*} {β b : ℝ}
    (s : R102OriginalSlabFrames n J β b) : ℝ :=
  ∑' p,r102SlabEigenWeight s.eRight β p

def R102OriginalSlabFrames.orderedTrace {n : ℕ} {J : Type*} {β b : ℝ}
    (s : R102OriginalSlabFrames n J β b) (hb : 0<β) (h : b∈Icc (0:ℝ) 1) : ℝ :=
  let τ := (r102_slab_clock_normalization hb h).1
  let c := r102CommonSpinOccupationBasis (n:=n) (J:=J)
  let A := realSpectralHeat s.left s.eLeft s.boundLeft τ.1
  let D := realSpectralHeat s.right s.eRight s.boundRight (sub_nonneg.mpr τ.2)
  ∑' p,inner ℝ (c p) (A (D (c p)))

theorem r102_actual_original_slab_frame_holder {n : ℕ} {J : Type*} {β b : ℝ}
    (s : R102OriginalSlabFrames n J β b) (hb : 0<β) (h : b∈Icc (0:ℝ) 1) :
    s.orderedTrace hb h≤(s.leftPartition)^b*(s.rightPartition)^(1-b) := by
  have e := r102_slab_clock_normalization hb h
  have H := r102_actual_two_slab_trace_basis_holder
    (r102CommonSpinOccupationBasis (n:=n) (J:=J)) s.left s.right s.eLeft s.eRight
    s.boundLeft s.boundRight hb e.1 s.sumLeft s.sumRight s.posLeft s.posRight s.doubleLeft s.doubleRight
  simpa only [R102OriginalSlabFrames.orderedTrace,R102OriginalSlabFrames.leftPartition,
    R102OriginalSlabFrames.rightPartition,e.2.1] using H

/-- The exact missing operator-to-path datum for already built slab
spectra. All three traces use one positive common free normalization C.
In particular the static temperatures are the full β, not the slab β·b
and β·(1-b). There is no pressure inequality or thermodynamic limit
among these hypotheses. -/
def R102OriginalFiniteSlabPartitionIdentity {n : ℕ} {J : Type*} {Γ β b : ℝ}
    (hb : 0<β) (h : b∈Icc (0:ℝ) 1) (B : Kern) (a w ε : ℝ)
    (g : Sample n) (s : R102OriginalSlabFrames n J β b) : Prop :=
  ∃ C>0,
    s.orderedTrace hb h =
      C*volumeZ Γ β 1 0 (B+r102OscModMark hb a w ε (r102IntervalModulation 0 b)
        (r102_interval_modulation_tame 0 b)) g ∧
    s.leftPartition=C*volumeZ Γ β 1 0 (r102SlabStaticMark hb B a w b ε 0) g ∧
    s.rightPartition=C*volumeZ Γ β 1 0 (r102SlabStaticMark hb B a w b ε 1) g

/-- Previously checked spectral Hölder, common-free-factor cancellation,
and exact finite quenched pressure receiver. Only the three normalized
identity equalities are consumed from the operator side. -/
theorem r102_original_finite_slab_excess_of_operator_identity
    {n : ℕ} {J : Type*} {Γ β a w b ε : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (h : b∈Icc (0:ℝ) 1) (B : Kern)
    (cert : ∀ᵐ g ∂disorder n, ∃ s : R102OriginalSlabFrames n J β b,
      R102OriginalFiniteSlabPartitionIdentity (Γ:=Γ) hb h B a w ε g s) :
    r102GenericTwoSlabExcess n Γ hb a w b ε B≤0 := by
  unfold r102GenericTwoSlabExcess
  apply sub_nonpos.mpr
  apply r102_original_interval_finite_pressure_of_partition hg hb le_rfl h.1 h.2
  filter_upwards [cert] with g certg
  obtain ⟨s,C,hC,hm,hl,hr⟩ := certg
  have H := r102_actual_original_slab_frame_holder s hb h
  rw [hm,hl,hr] at H
  have H' := r102_same_free_partition_two_slab hC
    (volume_pos hg hb 1 0 (r102SlabStaticMark hb B a w b ε 0) g).le
    (volume_pos hg hb 1 0 (r102SlabStaticMark hb B a w b ε 1) g).le H
  simpa only [r102_slab_static_mark_eq_offset,sub_zero] using H'

#print axioms r102_actual_original_slab_frame_holder
#print axioms r102_original_finite_slab_excess_of_operator_identity
end SK
