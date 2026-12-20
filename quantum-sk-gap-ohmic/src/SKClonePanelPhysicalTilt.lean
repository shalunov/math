module
public import SKOriginalPinTail
public import SKContinuumPressure
public import SKExpoAvg

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical
namespace SK
variable {n : ℕ}

def clonePanelCorrection (β a : ℝ) (K : Kern) (p : History n) : ℝ :=
  n * markTerm β a K p

/-- The original physical path law used for an actual added
    oscillator mark and exact diagonal correction. It is not the
    auxiliary scalar tree model or an independently chosen ring. -/
def clonePanelMarked (Γ β a : ℝ) (K : Kern) (g : Sample n) : Measure (History n) :=
  ENNReal.ofReal ((volumeZ Γ β 1 a K g)⁻¹) •
    (freeLoops n Γ β).withDensity (fun p => ENNReal.ofReal (pathWeight β 1 a K g p))

theorem clone_panel_correction_tame (β a : ℝ) (K : Kern) :
    Tame (clonePanelCorrection (n:=n) β a K) := by
  refine ⟨measurable_const.mul (mark_meas n β a K),n*(‖K‖+|a|),fun p=>?_⟩
  rw [clonePanelCorrection,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
  exact mul_le_mul_of_nonneg_left (mark_bound β a K p) (Nat.cast_nonneg _)

variable {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
include hΓ hβ

theorem clone_panel_volume_exact (a : ℝ) (K : Kern) (g : Sample n) :
    volumeZ Γ β 1 a K g = markedZ Γ β 0 g *
      expoZ (gibbsLoops (energy g) Γ β) (clonePanelCorrection β a K) := by
  let μ := freeLoops n Γ β
  have h1 := physical_tilt hΓ hβ g
  rw [free_partition n Γ β,← marked_zero hΓ hβ g] at h1
  unfold volumeZ expoZ
  have h2 : (fun p:History n=>pathWeight β 1 a K g p) =
      (fun p=>(expG β g p).toReal * Real.exp (clonePanelCorrection β a K p)) := by
    funext p
    simp only [pathWeight,one_mul,expG,ENNReal.toReal_ofReal (Real.exp_pos _).le,
      clonePanelCorrection,Real.exp_add]
  rw [h2]
  change (∫ p,(expG β g p).toReal • Real.exp (clonePanelCorrection β a K p) ∂freeLoops n Γ β) = _
  rw [← integral_withDensity_eq_integral_toReal_smul (expG_meas β g)
      (Eventually.of_forall (fun p=>by unfold expG; exact ENNReal.ofReal_lt_top)),h1,
    integral_smul_measure,ENNReal.toReal_ofReal (show 0≤markedZ Γ β 0 g from (volume_pos hΓ hβ 1 0 0 g).le),smul_eq_mul]

theorem clone_panel_marked_exact (a : ℝ) (K : Kern) (g : Sample n) :
    clonePanelMarked Γ β a K g =
      ENNReal.ofReal ((expoZ (gibbsLoops (energy g) Γ β) (clonePanelCorrection β a K))⁻¹) •
        (gibbsLoops (energy g) Γ β).withDensity
          (fun p => ENNReal.ofReal (Real.exp (clonePanelCorrection β a K p))) := by
  have h1 := physical_tilt hΓ hβ g
  rw [free_partition n Γ β,← marked_zero hΓ hβ g] at h1
  have h2 : (fun p:History n=>ENNReal.ofReal (pathWeight β 1 a K g p)) =
      (fun p=>expG β g p * ENNReal.ofReal (Real.exp (clonePanelCorrection β a K p))) := by
    funext p
    simp only [pathWeight,one_mul,expG,clonePanelCorrection,Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  have := gibbs_probability (energy g) hΓ hβ.le
  have hp : 0<markedZ Γ β 0 g := volume_pos hΓ hβ 1 0 0 g
  have hE := expo_pos (μ:=gibbsLoops (energy g) Γ β) (clone_panel_correction_tame (n:=n) β a K)
  unfold clonePanelMarked
  change _ = expG β g * (fun p => ENNReal.ofReal (Real.exp (clonePanelCorrection β a K p))) at h2
  rw [clone_panel_volume_exact hΓ hβ,h2,withDensity_mul _ (expG_meas β g)
      ((clone_panel_correction_tame (n:=n) β a K).1.exp.ennreal_ofReal),h1,
    withDensity_smul_measure,smul_smul,← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hp.le hE.le))]
  congr 2
  field_simp

theorem clone_panel_marked_probability (a : ℝ) (K : Kern) (g : Sample n) :
    IsProbabilityMeasure (clonePanelMarked Γ β a K g) := by
  have := gibbs_probability (energy g) hΓ hβ.le
  have ht := clone_panel_correction_tame (n:=n) β a K
  have hp := expo_pos (μ:=gibbsLoops (energy g) Γ β) ht
  constructor
  rw [clone_panel_marked_exact hΓ hβ,Measure.smul_apply,smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (tame_int (μ:=gibbsLoops (energy g) Γ β) (tame_exp ht))
      (Eventually.of_forall fun p=>(Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  change ENNReal.ofReal ((expoZ (gibbsLoops (energy g) Γ β) (clonePanelCorrection β a K))⁻¹ *
    expoZ (gibbsLoops (energy g) Γ β) (clonePanelCorrection β a K)) = 1
  rw [inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

theorem clone_panel_marked_domination (a : ℝ) (K : Kern) (g : Sample n) :
    clonePanelMarked Γ β a K g ≤ ENNReal.ofReal (Real.exp (n*(2*(‖K‖+|a|)))) •
      gibbsLoops (energy g) Γ β := by
  let μ := gibbsLoops (energy g) Γ β
  let f := clonePanelCorrection (n:=n) β a K
  let C : ℝ := n*(‖K‖+|a|)
  have := gibbs_probability (energy g) hΓ hβ.le
  have ht : Tame f := clone_panel_correction_tame β a K
  have hB (p : History n) : |f p|≤C := by
    simp only [f,C,clonePanelCorrection,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
    exact mul_le_mul_of_nonneg_left (mark_bound β a K p) (Nat.cast_nonneg _)
  have hz := (abs_le.mp (log_expo_bound (μ:=μ) ht hB)).1
  have hp := expo_pos (μ:=μ) ht
  have hi : (expoZ μ f)⁻¹≤Real.exp C := by
    have h := Real.exp_le_exp.mpr (show -Real.log (expoZ μ f)≤C from by linarith only [hz])
    simpa only [Real.exp_neg,Real.exp_log hp] using h
  have hd : μ.withDensity (fun p=>ENNReal.ofReal (Real.exp (f p))) ≤ ENNReal.ofReal (Real.exp C) • μ := by
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun p=>ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (le_abs_self _ |>.trans (hB p))))
  rw [clone_panel_marked_exact hΓ hβ]
  calc
    _ ≤ ENNReal.ofReal ((expoZ μ f)⁻¹) • (ENNReal.ofReal (Real.exp C) • μ) :=
      fun s=>by
        simp only [Measure.smul_apply,smul_eq_mul]
        have hd' := hd s
        rw [Measure.smul_apply,smul_eq_mul] at hd'
        exact mul_le_mul_right hd' _
    _ ≤ ENNReal.ofReal (Real.exp C) • (ENNReal.ofReal (Real.exp C) • μ) :=
      fun s=>by
        simp only [Measure.smul_apply,smul_eq_mul]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hi) _
    _ = _ := by
      rw [smul_smul,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      exact congrArg (fun z : ℝ=>ENNReal.ofReal (Real.exp z) • μ) (by dsimp [C]; ring)

end SK
end
end
#print axioms SK.clone_panel_marked_exact
#print axioms SK.clone_panel_marked_probability
#print axioms SK.clone_panel_marked_domination
