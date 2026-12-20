module
public import SKColdFiniteLineParity

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical ENNReal BigOperators
namespace SKCold.Current

/-- Divide the two original empty-sector normalizers in the exact
nonnegative extended-real inequalities, without assuming any convergence. -/
theorem normalizeSectorCover {Z : Type} {L C X : ℝ≥0∞} {F : Z → ℝ≥0∞}
    (hL0 : L≠0) (hLt : L≠∞) (hC0 : C≠0) (hCt : C≠∞)
    (h : L*X≤∑' z, F z*C) : X/C≤∑' z,F z/L := by
  calc
    X/C = (L*X)*(L⁻¹*C⁻¹) := by
      rw [div_eq_mul_inv]
      symm
      calc
        _ = (L*L⁻¹)*(X*C⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hL0 hLt,one_mul]
    _ ≤ (∑' z,F z*C)*(L⁻¹*C⁻¹) := mul_le_mul_of_nonneg_right h zero_le
    _ = _ := by
      rw [←ENNReal.tsum_mul_right]
      apply tsum_congr
      intro z
      calc
        _ = (C*C⁻¹)*(F z*L⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hC0 hCt,one_mul,div_eq_mul_inv]

theorem sectorCurrent_eq_single {E V : Type} [Fintype E] [Fintype V]
    (src dst : E → V) (J : E → ℝ) (A : V → Parity) :
    sectorCurrent E V src dst J A=singleSectorWeight src dst J A := by
  unfold sectorCurrent singleSectorWeight singleWeightR natParity
  apply tsum_congr
  intro m
  split_ifs <;> rfl

theorem singleSectorRatio_spin {E V : Type} [Fintype E] [Fintype V]
    (src dst : E → V) {J : E → ℝ} (hJ : ∀ e,0≤J e) (A : V → Parity) :
    singleSectorWeight src dst J A / singleSectorWeight src dst J 0 =
      ENNReal.ofReal (spinExpect (bondAction src dst J) A) := by
  have hp := spinPartition_empty_pos (bondAction src dst J)
  have hc : 0 < (Fintype.card (V → Parity) : ℝ) := by positivity
  rw [singleSector_eq_spinPartition src dst hJ,singleSector_eq_spinPartition src dst hJ,
    ←ENNReal.ofReal_div_of_pos (div_pos hp hc)]
  unfold spinExpect
  congr 1
  field_simp

theorem singleSector_empty_ne_zero {E V : Type} [Fintype E] [Fintype V]
    (src dst : E → V) {J : E → ℝ} (hJ : ∀ e,0≤J e) :
    singleSectorWeight src dst J 0≠0 := by
  rw [singleSector_eq_spinPartition src dst hJ]
  exact (ENNReal.ofReal_pos.mpr (div_pos (spinPartition_empty_pos _) (by positivity))).ne'

theorem singleSector_empty_ne_top {E V : Type} [Fintype E] [Fintype V]
    (src dst : E → V) {J : E → ℝ} (hJ : ∀ e,0≤J e) :
    singleSectorWeight src dst J 0≠∞ := by
  rw [singleSector_eq_spinPartition src dst hJ]
  exact ENNReal.ofReal_ne_top

section Original

variable {E C : Type} [Fintype E] [Fintype C] {r D : ℕ} [NeZero r]

def lineWindingExpectation (J : LineIndex C r D → ℝ) (z : ℤ) : ℝ≥0∞ :=
  if hz : z∈lineSites r D then ENNReal.ofReal
    (spinExpect (bondAction finiteLineSrc finiteLineDst J)
      (endpointParity (lineRoot r D) ⟨z,hz⟩)) else 0

omit [NeZero r] in
theorem lineWindingExpectation_eq {J : LineIndex C r D → ℝ} (hJ : ∀ e,0≤J e) (z : ℤ) :
    sectorCurrent (LineIndex C r D) ℤ (lineSrc (finiteLineLabels C r D)) (lineDst (finiteLineLabels C r D))
      J (endpointParity 0 z) /
      sectorCurrent (LineIndex C r D) ℤ (lineSrc (finiteLineLabels C r D)) (lineDst (finiteLineLabels C r D))
        J 0 = lineWindingExpectation J z := by
  unfold lineWindingExpectation
  by_cases hz : z∈lineSites r D
  · have h := line_sector_pair_eq J (lineRoot r D) ⟨z,hz⟩
    change sectorCurrent (LineIndex C r D) ℤ (lineSrc (finiteLineLabels C r D))
      (lineDst (finiteLineLabels C r D)) J (endpointParity 0 z)=_ at h
    rw [h,line_sector_zero_eq,dif_pos hz,singleSectorRatio_spin _ _ hJ]
  · simp [line_sector_off_zero J hz,hz]

/-- The normalized finite-range finite-mesh covering comparison for the exact
zero-field cyclic Ising response and the finite free line responses. All
unrestricted current sums and canonical transcript disjointness are checked.
Only the continuum winding passage is deliberately outside this result. -/
theorem normalized_finite_lattice_cover (orbit : E → Orbit r) (tag : E → C)
    (hloop : ∀ e,(orbit e).finish ≠ (orbit e).start)
    (hOT : Function.Injective (fun e => (orbit e,tag e)))
    (hD : ∀ e,(orbit e).displacement≤D)
    (Coup : ℕ → C → ℝ) (hC : ∀ d c,0≤Coup d c) (b : ZMod r) :
    let L := finiteLineLabels C r D
    let J := fun e => Coup (L e).1.2 (L e).2
    let K := fun e => Coup (orbit e).displacement (tag e)
    ENNReal.ofReal (spinExpect (bondAction (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K)
      (endpointParity 0 b)) ≤
      ∑' z : {z : ℤ // project r z=b}, lineWindingExpectation J z.val := by
  let L := finiteLineLabels C r D
  let J := fun e => Coup (L e).1.2 (L e).2
  let K := fun e => Coup (orbit e).displacement (tag e)
  have hJ : ∀ e,0≤J e := fun _ => hC _ _
  have hK : ∀ e,0≤K e := fun _ => hC _ _
  let lnorm := sectorCurrent (LineIndex C r D) ℤ (lineSrc L) (lineDst L) J 0
  let cnorm := sectorCurrent E (ZMod r) (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K 0
  have hl : lnorm=singleSectorWeight finiteLineSrc finiteLineDst J 0 := line_sector_zero_eq J
  have hc : cnorm=singleSectorWeight (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K 0 :=
    sectorCurrent_eq_single _ _ _ _
  have hl0 : lnorm≠0 := hl ▸ singleSector_empty_ne_zero finiteLineSrc finiteLineDst hJ
  have hlt : lnorm≠∞ := hl ▸ singleSector_empty_ne_top finiteLineSrc finiteLineDst hJ
  have hc0 : cnorm≠0 := hc ▸ singleSector_empty_ne_zero _ _ hK
  have hct : cnorm≠∞ := hc ▸ singleSector_empty_ne_top _ _ hK
  have h := normalizeSectorCover hl0 hlt hc0 hct
    (finiteInterval_sector_cover orbit tag hloop hOT hD Coup hC b)
  have hcyc :
      sectorCurrent E (ZMod r) (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K (endpointParity 0 b) /
        cnorm = ENNReal.ofReal (spinExpect (bondAction (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K)
          (endpointParity 0 b)) := by
    rw [hc,sectorCurrent_eq_single,singleSectorRatio_spin _ _ hK]
  rw [hcyc] at h
  exact h.trans (le_of_eq (tsum_congr fun z => lineWindingExpectation_eq hJ z.val))

end Original
end SKCold.Current
end

#print axioms SKCold.Current.normalizeSectorCover
#print axioms SKCold.Current.normalized_finite_lattice_cover
