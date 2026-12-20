module

public import SKSlabMeasure18
public import SKR102OriginalAllThreeScalarPartitions

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped ENNReal InnerProductSpace lp Classical
namespace SK.Slab19
open PhysicalRenewal.Mehl Next17 Slab18
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

variable {n m : ℕ} {Γ β b : ℝ}

def amp (m : ℕ) (c : ℝ) (i : Fin (m+1)) := if i=0 then c else 1

def force (β : ℝ) (a w : Fin (m+1) → ℝ) (i : Fin (m+1)) :=
  r102ProbeCoupling β (a i) (w i)

def aux (hb : 0<β) (a w : Fin (m+1) → ℝ) : Kern :=
  ∑ i : Fin m, a i.succ • probeMark hb (w i.succ)

def shift (hb : 0<β) (a w : Fin (m+1) → ℝ) (b ε : ℝ) :=
  aux hb a w + r102OscModMark hb (a 0) (w 0) ε (r102IntervalModulation 0 b)
    (r102_interval_modulation_tame 0 b)

theorem factor_eq (b ε : ℝ) (k : Fin 2) :
    r102SlabCouplingFactor b ε k = 1+ε*r102IntervalSlabValues 0 b k := by
  unfold r102SlabCouplingFactor r102IntervalSlabValues
  split <;> ring

/-- Split the actual finite bath at its distinguished mode. No change
to the ordered occupation trace or to the physical clock. -/
theorem separate_mode (β b ε : ℝ) (a w : Fin (m+1) → ℝ) (i j : Fin 2) :
    r102ReplicatedSlabRawMark β (β*b) w (force β a w)
      (amp m (r102SlabCouplingFactor b ε i)) (amp m (r102SlabCouplingFactor b ε j)) =
    r102ReplicatedSlabRawMark β (β*b) (r102SlabCalibratedFrequency (w 0) (fun k : Fin m => w k.succ))
      (r102SlabCalibratedCoupling β (a 0) (w 0) (fun k => a k.succ) (fun k => w k.succ))
      (r102SlabCalibratedMultiplier b ε i) (r102SlabCalibratedMultiplier b ε j) := by
  funext v
  unfold r102ReplicatedSlabRawMark
  rw [Fin.sum_univ_succ,Fintype.sum_option]
  simp only [force,r102SlabModeMultiplier,amp,factor_eq,if_true,Fin.succ_ne_zero,if_false,
    r102SlabCalibratedFrequency,r102SlabCalibratedCoupling,r102SlabCalibratedMultiplier]

theorem static_raw (hb : 0<β) (a w : Fin (m+1) → ℝ)
    (ha : ∀ i,0<a i) (hw : ∀ i,0<w i) (b ε : ℝ) (k : Fin 2) :
    r102ReplicatedSlabRawMark β (β*b) w (force β a w)
      (amp m (r102SlabCouplingFactor b ε k)) (amp m (r102SlabCouplingFactor b ε k)) =ᵐ[clock2]
    (r102SlabStaticMark hb (aux hb a w) (a 0) (w 0) b ε k : Kern) := by
  rw [separate_mode]
  exact r102_finite_static_auxiliaries_static_slab_mark hb (ha 0) (hw 0) b ε
    (fun i : Fin m => a i.succ) (fun i => w i.succ) (fun i => ha _) (fun i => hw _) k

theorem mixed_raw (hb : 0<β) (a w : Fin (m+1) → ℝ)
    (ha : ∀ i,0<a i) (hw : ∀ i,0<w i) (b ε : ℝ) :
    r102ReplicatedSlabRawMark β (β*b) w (force β a w)
      (amp m (r102SlabCouplingFactor b ε 0)) (amp m (r102SlabCouplingFactor b ε 1)) =ᵐ[clock2]
    (shift hb a w b ε : Kern) := by
  rw [separate_mode]
  exact r102_finite_static_auxiliaries_two_slab_mark hb (ha 0) (hw 0) b ε
    (fun i : Fin m => a i.succ) (fun i => w i.succ) (fun i => ha _) (fun i => hw _)

theorem anchored_profile (hb : 0<β) (a w : Fin (m+1) → ℝ)
    (ha : ∀ i,0<a i) (hw : ∀ i,0<w i) (b ε : ℝ) :
    let c := fun x => if x ∈ Ioc (0:ℝ) b then 1+ε*(1-b) else 1+ε*(0-b)
    ∀ᵐ v ∂clock2, shift hb a w b ε v =
      aux hb a w v + a 0 * oscillator β (w 0) v * (c v.1 * c v.2) := by
  intro c
  let f := r102IntervalModulation 0 b
  let tf := r102_interval_modulation_tame 0 b
  let O := r102OscModMark hb (a 0) (w 0) ε f tf
  have step (x : ℝ) : 1+ε*f x = c x := by
    by_cases h : x ∈ Ioc (0:ℝ) b <;> simp only [f,r102IntervalModulation,c,Set.indicator,h,if_true,if_false,sub_zero]
  filter_upwards [Lp.coeFn_add (aux hb a w) O,
    r102_original_modulated_probe_mark_ae hb (ha 0) (hw 0) ε f tf,ae_clock] with v he hm hv
  change (aux hb a w + O) v = _
  rw [he]
  change aux hb a w v + O v = _
  have hp : β^2/2*r102ProbeBath β (a 0) (w 0) (β*v.1-β*v.2) = a 0*oscillator β (w 0) v :=
    r102_physical_probe_pair_point hb (ha 0) (hw 0) v
      (time_gap (clock_duration hb hv.1) (clock_duration hb hv.2))
  rw [show O v=_ from hm,r102RawModulatedProbe,hp,step,step]

def wordMass (hn : 0<n) (Γ : ℝ) (hb : 0<β) (h : b ∈ Ioo (0:ℝ) 1)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) : ℝ≥0∞ :=
  r102ClosedTwoSlabScalarSum Γ β (β*b)
    (r102ReplicatedOriginalTwoSlabWord hn (mul_pos hb h.1)
      ((mul_lt_mul_of_pos_left h.2 hb).trans_eq (mul_one _)) hw U
      (force β a w) (amp m c) (amp m r) G)

theorem word_identification (hn : 0<n) (hg : 0≤Γ) (hb : 0<β) (h : b ∈ Ioo (0:ℝ) 1)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (K : Kern)
    (hK : r102ReplicatedSlabRawMark β (β*b) w (force β a w) (amp m c) (amp m r) =ᵐ[clock2] K) :
    (wordMass hn Γ hb h G a w hw U c r).toReal = freeFactor n Γ β w * volumeZ Γ β 1 0 K G := by
  have eq := r102_original_summed_two_slab_scalar_words hn hg (mul_pos hb h.1)
    ((mul_lt_mul_of_pos_left h.2 hb).trans_eq (mul_one _)) hw U (force β a w) (amp m c) (amp m r) hK G
  have hC : 0 < freeFactor n Γ β w := mul_pos
    (Micro.partition_pos (Micro.basis (0 : Cube n → ℝ) Γ) β)
    (r102_free_bath_partition_pos (Ω:=fun j : Mode n m => w j.2) (fun j => hw j.2) hb)
  unfold wordMass
  unfold r102CommonSlabSpinBathZfree at eq
  rw [common_prefactor] at eq
  rw [←eq,ENNReal.toReal_ofReal (mul_nonneg hC.le (volume_pos hg hb 1 0 K G).le)]

/-- Native scalar word sums for the two full-temperature comparisons and
the single anchored mixed partition, in the original finite mode type. -/
theorem anchored_words (hn : 0<n) (hg : 0≤Γ) (hb : 0<β) (h : b ∈ Ioo (0:ℝ) 1)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (ha : ∀ i,0<a i) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m)) (ε : ℝ) :
    let A := r102SlabCouplingFactor b ε
    let P := wordMass hn Γ hb h G a w hw U
    let C := freeFactor n Γ β w
    let K := r102SlabStaticMark hb (aux hb a w) (a 0) (w 0) b ε
    (P (A 0) (A 0)).toReal = C * volumeZ Γ β 1 0 (K 0) G ∧
    (P (A 1) (A 1)).toReal = C * volumeZ Γ β 1 0 (K 1) G ∧
    (P (A 0) (A 1)).toReal = C * volumeZ Γ β 1 0 (shift hb a w b ε) G := by
  intro A P C K
  have base := word_identification hn hg hb h G a w hw U
  exact ⟨base _ _ _ (static_raw hb a w ha hw b ε 0),base _ _ _ (static_raw hb a w ha hw b ε 1),
    base _ _ _ (mixed_raw hb a w ha hw b ε)⟩

end SK.Slab19
end
