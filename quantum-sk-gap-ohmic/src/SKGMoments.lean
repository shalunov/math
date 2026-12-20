module
public import SKGCompare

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
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}

abbrev GSeq := ℕ → ↥Band

def gSeq (β : ℝ) (A : ℝ → Measure (History 1)) (y : ℝ) (k : ℕ) :=
  boundBand (∫ p, timeMean β 0 p ^ k ∂A y)

def gCoord (i : ℕ) : C(GSeq, ℝ) :=
  ⟨fun z => (z i).val,continuous_subtype_val.comp (continuous_apply i)⟩

theorem g_word (k : Fin d → ℕ) : ∃ (m : ℕ) (l : Fin m → Fin d),
    ∀ i, (Finset.univ.filter (fun a => l a = i)).card = k i := by
  let I := Σ i, Fin (k i)
  let e := (Fintype.equivFin I).symm
  refine ⟨_,fun a => (e a).1,?_⟩
  intro i
  rw [Finset.card_filter, ← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  simp

theorem g_seq_val (β : ℝ) (A : ℝ → Measure (History 1))
    (h : ∀ y, IsProbabilityMeasure (A y)) (y : ℝ) (k : ℕ) :
    (gSeq β A y k).val = ∫ p, timeMean β 0 p ^ k ∂A y := by
  apply band_val
  rw [← Real.norm_eq_abs]
  have := h y
  simpa using norm_integral_le_of_norm_le_const
    (μ:=A y) (f:=fun p => timeMean β 0 p ^ k)
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs];exact time_power_cap β k p)

theorem g_seq_prod {μ ν : Measure ℝ} {A B : ℝ → Measure (History 1)}
    (ha : ∀ y, IsProbabilityMeasure (A y)) (hb' : ∀ y, IsProbabilityMeasure (B y))
    (h : gWords β μ ν A B) (k : Fin d → ℕ) :
    (∫ y, ∏ i, (gSeq β A y (k i)).val ∂μ) = ∫ y, ∏ i, (gSeq β B y (k i)).val ∂ν := by
  obtain ⟨m,l,r⟩ := g_word (Fin.append k (fun _ : Fin 2 => 0))
  have e := h (d+2) (by omega) m l
  simp only [g_seq_val β A ha,g_seq_val β B hb']
  have e0 (C : ℝ → Measure (History 1)) (c : ∀ y, IsProbabilityMeasure (C y)) (y : ℝ) :
      (∫ p, timeMean β 0 p ^ 0 ∂C y) = 1 := by have := c y; simp
  simpa only [r,Fin.prod_univ_add,Fin.append_left,Fin.append_right,e0 A ha,e0 B hb',
    Finset.prod_const_one,mul_one] using e

theorem g_seq_span {μ ν : Measure GSeq} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ d (k : Fin d → ℕ), (∫ z, ∏ i, (z (k i)).val ∂μ) =
      ∫ z, ∏ i, (z (k i)).val ∂ν) {f : C(GSeq,ℝ)}
    (hf : f ∈ Algebra.adjoin ℝ (Set.range gCoord)) :
    (∫ z, f z ∂μ) = ∫ z, f z ∂ν := by
  change f ∈ (Algebra.adjoin ℝ (Set.range gCoord)).toSubmodule at hf
  rw [Algebra.adjoin_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    have rep : ∃ (d : ℕ) (k : Fin d → ℕ), ∀ z, g z = ∏ i, (z (k i)).val := by
      change g ∈ Submonoid.closure (Set.range gCoord) at hg
      induction hg using Submonoid.closure_induction with
      | mem g a =>
        obtain ⟨n,rfl⟩ := a
        exact ⟨1,fun _ => n, fun z => by simp [gCoord]⟩
      | one => exact ⟨0,Fin.elim0,fun z => by simp⟩
      | mul x y _ _ i j =>
        obtain ⟨m,u,a⟩ := i
        obtain ⟨n,v,b⟩ := j
        exact ⟨m+n,Fin.append u v,fun z => by
          simp only [ContinuousMap.mul_apply,a,b,Fin.prod_univ_add,Fin.append_left,Fin.append_right]⟩
    obtain ⟨d,k,a⟩ := rep
    simp only [a,h d k]
  | zero => simp
  | add f g _ _ a b =>
    simp only [ContinuousMap.add_apply]
    rw [integral_add (compact_int μ f.continuous) (compact_int μ g.continuous),
      integral_add (compact_int ν f.continuous) (compact_int ν g.continuous),a,b]
  | smul c f _ a => simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,a]


theorem g_seq_unique {μ ν : Measure GSeq} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ d (k : Fin d → ℕ), (∫ z, ∏ i, (z (k i)).val ∂μ) =
      ∫ z, ∏ i, (z (k i)).val ∂ν) : μ = ν := by
  let A := Algebra.adjoin ℝ (Set.range gCoord)
  have ha : A.SeparatesPoints := by
    intro x y a
    obtain ⟨i,b⟩ := Function.ne_iff.mp a
    exact ⟨gCoord i, ⟨gCoord i, Algebra.subset_adjoin (Set.mem_range_self i),rfl⟩, fun c => b (Subtype.ext c)⟩
  have c (w : Measure GSeq) [IsFiniteMeasure w] :
      Continuous (fun f : C(GSeq,ℝ) => ∫ z, f z ∂w) := by
    apply continuous_iff_continuousAt.mpr
    intro f
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖f‖+1) (Eventually.of_forall fun l => l.continuous.aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖f‖ < ‖f‖+1 by linarith))] with l a
      exact Eventually.of_forall fun z => (l.norm_coe_le_norm z).trans a.le
    filter_upwards with z
    exact (show Continuous (fun l : C(GSeq,ℝ) => l z) by fun_prop).continuousAt
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(GSeq,ℝ) := ⟨f,f.continuous⟩
  have hg : g ∈ closure (A : Set C(GSeq,ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A ha g
  exact closure_minimal (fun _ a => g_seq_span h a) (isClosed_eq (c μ) (c ν)) hg


theorem g_seq_thermal (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) (s : ℝ) :
    Continuous (gSeq β (thermalTilt Γ hb D s)) := by
  apply continuous_pi
  intro k
  change Continuous (fun y : ℝ => boundBand (fieldPower Γ hb k (D,s,y)))
  have h := (power_cont hg hb k).comp (f:=fun y : ℝ => (D,s,y)) (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact band_continuous.comp h

theorem g_seq_kernel (β : ℝ) (L : Kernel ℝ (History 1)) [IsMarkovKernel L] :
    Measurable (gSeq β L) := by
  apply measurable_pi_lambda
  intro i
  exact band_continuous.measurable.comp
    (((mean_tame β 0).1.pow_const i).stronglyMeasurable.integral_kernel (κ:=L)).measurable

theorem g_seq_map (hg : 0 ≤ Γ) (hb : 0 < β) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
    (h : gWords β μ ν (thermalTilt Γ hb D s) L) :
    μ.map (gSeq β (thermalTilt Γ hb D s)) = ν.map (gSeq β L) := by
  apply g_seq_unique
  intro d k
  have b : Continuous (fun z : GSeq => ∏ i, (z (k i)).val) := by fun_prop
  rw [integral_map (g_seq_thermal hg hb D s).measurable.aemeasurable b.aestronglyMeasurable,
      integral_map (g_seq_kernel β L).aemeasurable b.aestronglyMeasurable]
  exact g_seq_prod (fun y => by rw [thermal_identification hg];exact conditional_prob hg hb _ _ _)
    (fun _ => inferInstance) h k

theorem g_seq_hit (hg : 0 ≤ Γ) (hb : 0 < β) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
    (h : gWords β μ ν (thermalTilt Γ hb D s) L) :
    ∀ᵐ u ∂ν, ∃ y, gSeq β (thermalTilt Γ hb D s) y = gSeq β L u := by
  let f := gSeq β (thermalTilt Γ hb D s)
  have c : Continuous f := g_seq_thermal hg hb D s
  have r : MeasurableSet (Set.range f) := by
    obtain ⟨K,k,e⟩ := isSigmaCompact_range c
    rw [← e]; exact MeasurableSet.iUnion fun i => (k i).measurableSet
  have e : ∀ᵐ z ∂ν.map (gSeq β L), z ∈ Set.range f := by
    rw [← g_seq_map hg hb h]
    exact (ae_map_iff c.measurable.aemeasurable r).mpr (Eventually.of_forall fun y => ⟨y,rfl⟩)
  exact (ae_map_iff (g_seq_kernel β L).aemeasurable r).mp e

-- REPORTS
end SK
end
end
#check SK.g_word
#print axioms SK.g_word
#check SK.g_seq_val
#print axioms SK.g_seq_val
#check SK.g_seq_prod
#print axioms SK.g_seq_prod
#check SK.g_seq_span
#print axioms SK.g_seq_span
#check SK.g_seq_unique
#print axioms SK.g_seq_unique
#check SK.g_seq_thermal
#print axioms SK.g_seq_thermal
#check SK.g_seq_kernel
#print axioms SK.g_seq_kernel
#check SK.g_seq_map
#print axioms SK.g_seq_map
#check SK.g_seq_hit
#print axioms SK.g_seq_hit
