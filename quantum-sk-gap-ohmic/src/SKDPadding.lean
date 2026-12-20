module
public import SKDTransfer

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

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

theorem idle_power (hg : 0 ≤ Γ) (hb : 0 < β) (b : PointBias) :
    fieldPower Γ hb 0 b = 1 := by
  unfold fieldPower localPower
  rw [thermal_identification hg]
  have := conditional_prob hg hb (shiftedMark (β^2/4) 0 b.1) b.2.1 b.2.2
  simp

theorem pad_word (hg : 0 ≤ Γ) (hb : 0 < β) (r : Fin d ↪ ℕ) (l : Fin m → Fin d)
    (u : ∀ i, r i < n) (y : BiasTape) :
    biasWord Γ hb r l y =
      biasWord Γ hb (initialPins n) (fun a => ⟨r (l a),u _⟩) y := by
  let e : Fin d → Fin n := fun i => ⟨r i,u i⟩
  have b : Function.Injective e := fun _ _ q => r.injective (congrArg Fin.val q)
  let g (i : Fin n) := fieldPower Γ hb (Finset.univ.filter (fun a => e (l a) = i)).card
    (pinnedBias hb i.val y)
  change _ = ∏ i, g i
  have z : ∏ i ∈ Finset.univ.image e, g i = ∏ i, g i := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro i _ hi
    have a : Finset.univ.filter (fun a => e (l a) = i) = ∅ := by
      ext t
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun v => hi (Finset.mem_image.mpr ⟨l t,Finset.mem_univ _,v.2⟩)
    unfold g
    rw [a,Finset.card_empty,idle_power hg]
  rw [← z,Finset.prod_image b.injOn]
  unfold biasWord g
  simp only [b.eq_iff]
  rfl

def projectPanel (p : n ≤ d) (F : PinPanel n →ᵇ ℝ) : PinPanel d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun A => F (fun i => A (Fin.castLE p i.1, Fin.castLE p i.2)))
    (F.continuous.comp (continuous_pi fun _ => continuous_apply _)) ‖F‖
    (fun _ => F.norm_coe_le_norm _)

def finiteSiteTest (F : PinPanel d →ᵇ ℝ) : MarkedPanel d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => F x.1 * panelMoment true x)
    ((F.continuous.comp continuous_fst).mul (panel_moment_cont true d)) ‖F‖ fun x => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs];exact abs_le.mpr x.2.1.property)).trans (F.norm_coe_le_norm _)

theorem finite_site_cap {F : PinPanel d →ᵇ ℝ} (a : ∀ x, |F x| ≤ 1) (x : MarkedPanel d) :
    |finiteSiteTest F x| ≤ 1 := by
  change |F x.1 * panelMoment true x| ≤ 1
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr x.2.1.property)).trans (a _)

-- REPORTS
end SK
end
end
#check SK.idle_power
#print axioms SK.idle_power
#check SK.pad_word
#print axioms SK.pad_word
#check SK.finite_site_cap
#print axioms SK.finite_site_cap
