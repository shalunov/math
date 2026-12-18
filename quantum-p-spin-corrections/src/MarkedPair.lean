module

public import BareNoDeletion
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal
namespace Paper3.UnfrozenUpper

/-- Exact joint distribution of two distinct labels of a finite,
    unnormalized measurable rectangle. -/
theorem pair_marginal {m : ℕ} {i j : Fin m} (hij : i ≠ j) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    (Measure.pi (fun _ : Fin m => μ)).map (fun u => (u i,u j)) =
      (μ Set.univ)^(m-2) • μ.prod μ := by
  let a : (Fin m → ℝ) → ℝ × ℝ := fun u => (u i,u j)
  have ha : Measurable a := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  haveI := Measure.isFiniteMeasure_map (Measure.pi (fun _ : Fin m => μ)) a
  change (Measure.pi (fun _ : Fin m => μ)).map a = _
  apply Measure.ext_prod
  intro S T hS hT
  let E (z : Fin m) := if z=i then S else if z=j then T else Set.univ
  have he : a ⁻¹' (S ×ˢ T) = Set.univ.pi E := by
    ext u
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi,a]
    constructor
    · rintro ⟨hu,hv⟩ z
      by_cases hz : z=i
      · simpa [E,hz] using hu
      by_cases ht : z=j
      · simpa [E,ht,hij.symm] using hv
      simp [E,hz,ht]
    · intro h
      exact ⟨by simpa [E] using h i,by simpa [E,hij.symm] using h j⟩
  rw [Measure.map_apply ha (hS.prod hT), he,Measure.pi_pi, Measure.smul_apply,
    Measure.prod_prod, smul_eq_mul]
  have hi : i ∈ (Finset.univ : Finset (Fin m)) := mem_univ _
  have hj : j ∈ (Finset.univ : Finset (Fin m)).erase i := by simp [hij.symm]
  have heq : (∏ z ∈ ((Finset.univ : Finset (Fin m)).erase i).erase j, μ (E z)) =
      (μ Set.univ)^(m-2) := by
    calc
      _ = ∏ _z ∈ ((Finset.univ : Finset (Fin m)).erase i).erase j, μ Set.univ := by
        apply Finset.prod_congr rfl
        intro z hz
        simp [E,(Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1,(Finset.mem_erase.mp hz).1]
      _ = _ := by
        rw [Finset.prod_const,Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi,
          Finset.card_univ,Fintype.card_fin]
        congr 1
  rw [← Finset.prod_erase_mul _ _ hi, ← Finset.prod_erase_mul _ _ hj,heq]
  simp [E,hij.symm,mul_comm,mul_assoc,mul_left_comm]

/-- The close-neighbor relation on the circle can be covered by three
    intervals on the full real line. Counting all three costs at most
    6η rather than the sharp 2η; this loses no upper coefficient. -/
def circBand (L eta : ℝ) : Set (ℝ × ℝ) :=
  {z | z.2 ∈ Icc (z.1-eta) (z.1+eta) ∪
      Icc (z.1+L-eta) (z.1+L+eta) ∪ Icc (z.1-L-eta) (z.1-L+eta)}

theorem circBand_meas (L eta : ℝ) : MeasurableSet (circBand L eta) := by
  have h (d : ℝ) : MeasurableSet {z : ℝ × ℝ |
      z.2 ∈ Icc (z.1+d-eta) (z.1+d+eta)} :=
    (measurableSet_le ((measurable_fst.add_const _).sub_const _) measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_fst.add_const _).add_const _))
  convert ((h 0).union (h L)).union (h (-L)) using 1
  ext z; simp [circBand,sub_eq_add_neg]

theorem band_row {L eta : ℝ} (heta : 0 ≤ eta) (x : ℝ) :
    (volume.restrict (Icc (0:ℝ) L)) (Prod.mk x ⁻¹' circBand L eta) ≤ ENNReal.ofReal (6*eta) := by
  calc
    _ ≤ volume (Prod.mk x ⁻¹' circBand L eta) := Measure.restrict_le_self _
    _ ≤ ENNReal.ofReal (2*eta) + ENNReal.ofReal (2*eta) + ENNReal.ofReal (2*eta) := by
      change volume (Icc (x-eta) (x+eta) ∪ Icc (x+L-eta) (x+L+eta) ∪
          Icc (x-L-eta) (x-L+eta)) ≤ _
      refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl) |>.trans ?_
      simp only [Real.volume_Icc]
      ring_nf
      exact le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

def pairNear (L eta : ℝ) (B : Set ℝ) := (B ×ˢ (Set.univ : Set ℝ)) ∩ circBand L eta

theorem pairNear_meas {B : Set ℝ} (hB : MeasurableSet B) (L eta : ℝ) :
    MeasurableSet (pairNear L eta B) := (hB.prod MeasurableSet.univ).inter (circBand_meas _ _)

theorem pairNear_mass {L eta : ℝ} (heta : 0 ≤ eta) {B : Set ℝ}
    (hB : MeasurableSet B) (hBL : B ⊆ Icc 0 L) :
    let μ := volume.restrict (Icc (0:ℝ) L)
    (μ.prod μ) (pairNear L eta B) ≤ volume B * ENNReal.ofReal (6*eta) := by
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) L)
  change (μ.prod μ) _ ≤ _
  rw [Measure.prod_apply (pairNear_meas hB L eta)]
  calc
    _ ≤ ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal (6*eta)) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        have h : Prod.mk x ⁻¹' pairNear L eta B = Prod.mk x ⁻¹' circBand L eta := by
          ext y; simp [pairNear,hx]
        change μ (Prod.mk x ⁻¹' pairNear L eta B) ≤ _
        rw [h]; exact band_row heta _
      · rw [Set.indicator_of_notMem hx]
        have h : Prod.mk x ⁻¹' pairNear L eta B = ∅ := by
          ext y; simp [pairNear,hx]
        change μ (Prod.mk x ⁻¹' pairNear L eta B) ≤ _
        rw [h,measure_empty]
    _ = _ := by
      rw [lintegral_indicator_const hB, Measure.restrict_apply hB, inter_eq_left.mpr hBL, mul_comm]

/-- Marked ordered pair bound for the exact unnormalized clock cube,
    without assuming independent normalized clocks. -/
theorem marked_pair_cube {L eta : ℝ} (hL : 0≤L) (heta : 0≤eta)
    {B : Set ℝ} (hB : MeasurableSet B) (hBL : B⊆Icc 0 L)
    {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    let μ := volume.restrict (Icc (0:ℝ) L)
    (Measure.pi (fun _ : Fin m => μ)) ((fun u => (u i,u j)) ⁻¹' pairNear L eta B) ≤
      ENNReal.ofReal (L^(m-2)) * (volume B * ENNReal.ofReal (6*eta)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) L)
  have hm : Measurable (fun u : Fin m → ℝ => (u i,u j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  change _ ≤ _
  rw [← Measure.map_apply hm (pairNear_meas hB L eta), pair_marginal hij,
    Measure.smul_apply, smul_eq_mul]
  have hu : μ Set.univ = ENNReal.ofReal L := by simp [μ,Real.volume_Icc]
  rw [hu,← ENNReal.ofReal_pow hL]
  gcongr
  exact pairNear_mass heta hB hBL

end Paper3.UnfrozenUpper
