module
public import SKRCaps

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

open TopologicalSpace

theorem cut_interval (h : dualRegular hb x j) (t : ℝ) :
    x.1 ∈ radiusCut hb j t ↔ cloneActualDualRadius hb x j ≤ t :=
  ⟨fun w => csSup_le ⟨0,clone_dual_radius_zero_mem hb x j⟩ w,
    fun w _ hz => (le_csSup h.2 hz).trans w⟩

def pinPower (r : ℕ ↪ ℕ) (k : ℕ) : ℕ ↪ ℕ := ⟨r^[k],r.injective.iterate k⟩

theorem pin_power_shift (r : ℕ ↪ ℕ) (A : FullBlocks) (k : ℕ) :
    (shiftBlocks r)^[k] A = shiftBlocks (pinPower r k) A :=
  funext fun _ => block_iterate A r k _ _

theorem marked_return (h : retainedAlong hg hb N i ρ) (r : ℕ ↪ ℕ) (j : ℕ) (a b : ℝ) :
    ∀ᵐ x ∂ρ.toMeasure, cloneActualDualRadius hb x j ∈ Set.Ioc a b →
    ∀ U ∈ 𝓝 x.1, ∃ᶠ k in atTop, (shiftBlocks r)^[k] x.1 ∈ U ∧
      cloneActualDualRadius hb x (r^[k] j) ∈ Set.Ioc a b := by
  let S := radiusCut hb j b \ radiusCut hb j a
  have m : MeasurableSet S := (cut_closed hb _ _).measurableSet.diff (cut_closed hb _ _).measurableSet
  have c : ∀ V ∈ countableBasis FullBlocks, ∀ᵐ A ∂ρ.toMeasure.map Prod.fst, A ∈ V ∩ S →
      ∃ᶠ k in atTop, (shiftBlocks r)^[k] A ∈ V ∩ S := fun V hv =>
    (block_preserving h r).conservative.ae_mem_imp_frequently_image_mem
      ((isOpen_of_mem_countableBasis hv).measurableSet.inter m).nullMeasurableSet
  filter_upwards [dual_regular h,ae_of_ae_map measurable_fst.aemeasurable
    ((ae_ball_iff (countable_countableBasis FullBlocks)).mpr c),ae_of_ae_map measurable_fst.aemeasurable
    (ae_all_iff.mpr fun k => cut_shift_ae h (pinPower r k) j b)] with x p d w
  intro u U hU
  obtain ⟨V,v,z,e⟩ := (isBasis_countableBasis FullBlocks).mem_nhds_iff.mp hU
  have y : x.1 ∈ S := ⟨(cut_interval (p j) _).mpr u.2,
    fun l => u.1.not_ge ((cut_interval (p j) _).mp l)⟩
  apply (d V v ⟨z,y⟩).mono
  rintro k ⟨k₁,k₂,k₃⟩
  rw [pin_power_shift] at k₂ k₃
  refine ⟨e k₁,lt_of_not_ge fun t => ?_,(cut_interval (p _) _).mp (w k k₂)⟩
  exact k₃ (cut_shift hb (pinPower r k) j a ((cut_interval (p _) _).mpr t))

theorem fine_return (h : retainedAlong hg hb N i ρ) (j : ℕ) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ n : ℕ, ∀ U ∈ 𝓝 x.1, ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ, 0 < k ∧ (shiftBlocks (movePin j n))^[k] x.1 ∈ U ∧
      dist (cloneActualDualRadius hb x ((movePin j n)^[k] j)) (cloneActualDualRadius hb x j) < ε := by
  apply ae_all_iff.mpr
  intro n
  filter_upwards [ae_all_iff.mpr fun a : ℚ => ae_all_iff.mpr fun b : ℚ =>
    marked_return h (movePin j n) j a b] with x p
  intro U u ε l
  let s := cloneActualDualRadius hb x j
  obtain ⟨a,aa,ab⟩ := exists_rat_btwn (show s-ε < s by linarith)
  obtain ⟨b,ba,bb⟩ := exists_rat_btwn (show s < s+ε by linarith)
  obtain ⟨k,⟨w,z,t⟩,v⟩ := ((p a b ⟨ab,ba.le⟩ U u).and_eventually (eventually_gt_atTop 0)).exists
  exact ⟨k,v,w,by rw [Real.dist_eq,abs_lt]; change _ < _ - s ∧ _ - s < _; constructor <;> linarith⟩

-- REPORTS
end SK
end
end
#check SK.cut_interval
#print axioms SK.cut_interval
#check SK.pin_power_shift
#print axioms SK.pin_power_shift
#check SK.marked_return
#print axioms SK.marked_return
#check SK.fine_return
#print axioms SK.fine_return
