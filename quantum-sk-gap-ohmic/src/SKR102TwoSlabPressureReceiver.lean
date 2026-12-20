module

public import SKR102TwoSlabNormalized
public import SKR102IntervalOscillatorModulation
public import SKPressureTail

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Set
open scoped ENNReal Classical Topology
namespace SK
open PhysicalRenewal.Mehl

/-- The same free spin/oscillator normalization cancels for the mixed
two-slab partition and the two literal static comparison partitions. -/
theorem r102_same_free_partition_two_slab {C M T₀ T₁ θ : ℝ}
    (hc : 0<C) (h₀ : 0≤T₀) (h₁ : 0≤T₁)
    (ineq : C*M≤(C*T₀)^θ*(C*T₁)^(1-θ)) :
    M≤T₀^θ*T₁^(1-θ) := by
  rw [Real.mul_rpow hc.le h₀,Real.mul_rpow hc.le h₁] at ineq
  have E : (C^θ*T₀^θ)*(C^(1-θ)*T₁^(1-θ))=C*(T₀^θ*T₁^(1-θ)) := by
    calc
      _ = (C^θ*C^(1-θ))*(T₀^θ*T₁^(1-θ)) := by ring
      _ = _ := by rw [←Real.rpow_add hc,show θ+(1-θ)=1 by ring,Real.rpow_one]
  rw [E] at ineq
  exact (mul_le_mul_iff_right₀ hc).mp ineq

/-- Exact original finite normalized (quenched) pressure difference
from its sample-wise partition inequalities. Same sample and same
reference mark on each occurrence. All integrability is inherited from
the already checked SK finite pressure, not an additional hypothesis. -/
theorem r102_original_two_slab_finite_pressure
    {n : ℕ} {Γ β θ : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (M J S₀ S₁ : Kern)
    (hMixed : ∀ᵐ g ∂disorder n, volumeZ Γ β 1 0 M g ≤
      (volumeZ Γ β 1 0 S₀ g)^θ*(volumeZ Γ β 1 0 S₁ g)^(1-θ)) :
    physicalPressure n Γ β M-physicalPressure n Γ β J ≤
      θ*(physicalPressure n Γ β S₀-physicalPressure n Γ β J)+
        (1-θ)*(physicalPressure n Γ β S₁-physicalPressure n Γ β J) := by
  have i (K : Kern) : Integrable (fun g : Sample n=>samplePressure Γ β 1 0 g K) (disorder n) :=
    (volume_ltwo hg hb n 1 0 K).integrable (by norm_num)
  have ineq : (fun g : Sample n=>samplePressure Γ β 1 0 g M-samplePressure Γ β 1 0 g J)
    ≤ᵐ[disorder n] (fun g=>θ*(samplePressure Γ β 1 0 g S₀-samplePressure Γ β 1 0 g J)+
      (1-θ)*(samplePressure Γ β 1 0 g S₁-samplePressure Γ β 1 0 g J)) := by
    filter_upwards [hMixed] with g h
    have h' := r102_two_slab_common_reference_log (volume_pos hg hb 1 0 M g)
      (volume_pos hg hb 1 0 S₀ g) (volume_pos hg hb 1 0 S₁ g) (Zref:=volumeZ Γ β 1 0 J g) h
    simp only [samplePressure,←sub_div,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
  let p := fun (K : Kern) (g : Sample n)=>samplePressure Γ β 1 0 g K
  have iM : Integrable (fun g=>p M g-p J g) (disorder n) := (i M).sub (i J)
  have i₀ : Integrable (fun g=>p S₀ g-p J g) (disorder n) := (i S₀).sub (i J)
  have i₁ : Integrable (fun g=>p S₁ g-p J g) (disorder n) := (i S₁).sub (i J)
  have im₀ : Integrable (fun g=>θ*(p S₀ g-p J g)) (disorder n) := i₀.const_mul θ
  have im₁ : Integrable (fun g=>(1-θ)*(p S₁ g-p J g)) (disorder n) := i₁.const_mul (1-θ)
  have both : Integrable (fun g=>θ*(p S₀ g-p J g)+(1-θ)*(p S₁ g-p J g)) (disorder n) := im₀.add im₁
  have A := integral_mono_ae iM both ineq
  have intDiff (K : Kern) : (∫ g,p K g-p J g ∂disorder n)=
      (∫ g,p K g ∂disorder n)-(∫ g,p J g ∂disorder n) := integral_sub (i K) (i J)
  rw [intDiff, integral_add im₀ im₁,integral_const_mul,integral_const_mul,intDiff,intDiff] at A
  exact A

/-- Exact interval marks of the manuscript; this transfers the
pointwise normalized trace comparison into the existing finite pressure
family, without taking any n or mark limit. -/
theorem r102_original_interval_finite_pressure_of_partition
    {n : ℕ} {Γ β a w l r ε : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (_h0 : 0≤l) (_hlr : l≤r) (_h1 : r≤1) (B : Kern)
    (hMixed : ∀ᵐ g ∂disorder n,
      volumeZ Γ β 1 0 (B+r102OscModMark hb a w ε (r102IntervalModulation l r)
        (r102_interval_modulation_tame l r)) g ≤
      (volumeZ Γ β 1 0
        (B+a • probeMark hb w+r102StaticOscModOffset a (r102IntervalSlabValues l r 0) ε • probeMark hb w) g)^(r-l) *
      (volumeZ Γ β 1 0
        (B+a • probeMark hb w+r102StaticOscModOffset a (r102IntervalSlabValues l r 1) ε • probeMark hb w) g)^(1-(r-l))) :
    physicalPressure n Γ β
      (B+r102OscModMark hb a w ε (r102IntervalModulation l r)
        (r102_interval_modulation_tame l r))-
      physicalPressure n Γ β (B+a • probeMark hb w) ≤
      ∑ i,r102IntervalSlabWeights l r i*
        (physicalPressure n Γ β
          (B+a • probeMark hb w+r102StaticOscModOffset a (r102IntervalSlabValues l r i) ε • probeMark hb w)-
          physicalPressure n Γ β (B+a • probeMark hb w)) := by
  simpa [Fin.sum_univ_two,r102IntervalSlabWeights] using r102_original_two_slab_finite_pressure
    (θ:=r-l) hg hb _ (B+a • probeMark hb w) _ _ hMixed

end SK
#print axioms SK.r102_same_free_partition_two_slab
#print axioms SK.r102_original_two_slab_finite_pressure
#print axioms SK.r102_original_interval_finite_pressure_of_partition
