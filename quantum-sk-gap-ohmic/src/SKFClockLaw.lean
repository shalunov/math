module
public import SKFJointJets

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


variable [IsProbabilityMeasure α] {hg : 0 ≤ Γ} {η : ℝ → ProbabilityMeasure ℝ}

theorem identified_continuity (a : actualForward hg hb X α η) :
    Continuous (momentAt (backwardHeat Γ β X α) η) ∧
    Continuous (clockRate β (backwardHeat Γ β X α) η) := by
  have l {r : ℕ → ℝ} {s : ℝ} (e : Tendsto r atTop (𝓝 s)) :=
    squared_jets ((forward_continuous a).tendsto _ |>.comp e) (flow_local (α:=α) hg hb X e)
      (fun _ => backward_smooth hg hb X _ _) (fun _ => flow_second hg hb X _)
      (backward_smooth hg hb X _ _) (flow_second hg hb X _)
  exact ⟨continuous_iff_seqContinuous.mpr (fun _ _ e => (l e).1),
    continuous_iff_seqContinuous.mpr (fun _ _ e => (l e).2.const_mul (β^2))⟩

def slopeObservation (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (k i j : ℕ) :=
  ∫ y, deriv (trailing Γ β X α k j) y ^ 2 ∂(forwardGrid hg hb X α k i).toMeasure

def bracketValue (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (k i j : ℕ) :=
  β^2 * ∫ y, deriv (deriv (trailing Γ β X α k j)) y ^ 2 ∂(forwardGrid hg hb X α k i).toMeasure

theorem moving_tests (a : actualForward hg hb X α η) (h : t ∈ Set.Icc (0:ℝ) 1)
    {i j : ℕ → ℕ} (u : tracks i t) (v : tracks j t) :
    Tendsto (fun k => slopeObservation hg hb X α k (i k) (j k)) atTop
      (𝓝 (momentAt (backwardHeat Γ β X α) η t)) ∧
    Tendsto (fun k => bracketValue hg hb X α k (i k) (j k)) atTop
      (𝓝 (clockRate β (backwardHeat Γ β X α) η t)) := by
  have p (k) := trailing_spatial (α:=α) hg hb X k (j k)
  have l := squared_jets (a t i (by rwa [clamp_own h])) (trailing_local (α:=α) hg hb X v)
    (fun n => (p n).smooth) (fun n => spatial_square (p n) ⟨le_rfl,zero_le_one⟩)
    (backward_smooth hg hb X α t) (flow_second hg hb X _)
  exact ⟨l.1,l.2.const_mul _⟩

theorem square_tame (a : heatSmooth F) : Tame (fun x => deriv F x ^ 2) :=
  tame_sq ⟨measurable_deriv _,1,fun x => (a x).1⟩

theorem mesh_slopeObservation (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {i : ℕ} (u : i < k+1) :
    meshWeight Γ β X α k i = slopeObservation hg hb X α k i (i+1) := by
  obtain ⟨_,h⟩ := trailing_control (α:=α) hg hb X k i
  have b := square_tame (trailing_spatial (α:=α) hg hb X k (i+1)).smooth
  rw [meshWeight,carried_pull _ _ _ _ _ u]
  exact (march_pull h (w:=slabMass α k) (fun _ => measureReal_nonneg) (width β k) i b).symm

theorem identified_clock (a : actualForward hg hb X α η)
    {S : ℝ → ℝ} (c : Continuous S)
    (l : ∀ t ∈ Set.Ico (0:ℝ) 1, Tendsto (fun k => meshWeight Γ β X α k (clockIndex k t))
      atTop (𝓝 (S t))) : Set.EqOn (momentAt (backwardHeat Γ β X α) η) S (Set.Icc (0:ℝ) 1) := by
  have e : Set.EqOn (momentAt (backwardHeat Γ β X α) η) S (Set.Ico (0:ℝ) 1) := by
    intro s hs
    have v : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
    have y := (moving_tests a v (tracks_floor (r:=fun _ => s) (fun _ => v) tendsto_const_nhds)
      (tracks_right hs)).1
    exact tendsto_nhds_unique (y.congr' (Eventually.of_forall fun k =>
      (mesh_slopeObservation hg hb X (inner_index k hs)).symm)) (l s hs)
  rw [←closure_Ico (by norm_num : (0:ℝ) ≠ 1)]
  exact e.closure (identified_continuity a).1 c
-- REPORTS
end SK
end
end
#check SK.identified_continuity
#print axioms SK.identified_continuity
#check SK.moving_tests
#print axioms SK.moving_tests
#check SK.square_tame
#print axioms SK.square_tame
#check SK.mesh_slopeObservation
#print axioms SK.mesh_slopeObservation
#check SK.identified_clock
#print axioms SK.identified_clock
