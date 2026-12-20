module
public import SKRBatchData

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
set_option maxHeartbeats 100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {l : ℕ} {J : Sample n}

open scoped ProbabilityTheory

theorem block_part_e (β : ℝ) (d : ℕ) (n l : ℕ) : Measurable (fun z : BathDraw n d l => fun j : RepGrid l d =>
      Rblock β (z j.1.1 j.1.2).1 (z j.2.1 j.2.2).1) :=
    Measurable.of_eval fun j => (clone_panel_full_meas (n:=n) (R:=Fin l × Fin d) β j.1 j.2).comp (f:=fun z : BathDraw n d l => fun i : Fin l × Fin d => (z i.1 i.2).1) (by fun_prop)

theorem block_part_f (β : ℝ) (d : ℕ) (n l : ℕ) : Measurable (fun z : BathDraw n d l => fun j : RepGrid l d =>
      Rblock β (z j.1.1 j.1.2).2 (z j.2.1 j.2.2).2) :=
    Measurable.of_eval fun j => (clone_panel_full_meas (n:=1) (R:=Fin l × Fin d) β j.1 j.2).comp (f:=fun z : BathDraw n d l => fun i : Fin l × Fin d => (z i.1 i.2).2) (by fun_prop)

theorem block_part_g (β : ℝ) (w : Fin m → Fin d) (n l : ℕ) : Measurable (fun z : BathDraw n d l => fun i =>
      clone_original_actual_empirical_moment β w (fun a => (z i a).1)) :=
    Measurable.of_eval fun i => (clone_empirical_moment_meas (n:=n) β w).comp
      (f:=fun z : BathDraw n d l => fun a => (z i a).1) (by fun_prop)

theorem block_part_j (β : ℝ) (w : Fin m → Fin d) (n l : ℕ) : Measurable (fun z : BathDraw n d l => fun i =>
      cloneOriginalSiteMoment β w (fun a => (z i a).2) 0) :=
    Measurable.of_eval fun i => (clone_original_site_moment_meas β w (0:Fin 1)).comp
      (f:=fun z : BathDraw n d l => fun a => (z i a).2) (by fun_prop)

theorem panel_data_meas (β : ℝ) (w : Fin m → Fin d) (n l : ℕ) :
    Measurable (panelData (n:=n) (l:=l) β w) := by
  unfold panelData
  apply Measurable.prodMk measurable_const
  apply Measurable.prodMk (block_part_e β d n l)
  apply Measurable.prodMk (block_part_f β d n l)
  exact (block_part_g β w n l).prodMk (block_part_j β w n l)

instance sampled_markov (hg : 0 ≤ Γ) (hb : 0 < β) (n d l : ℕ) :
    IsMarkovKernel (sampledBathKernel hg hb n d l) := by
  constructor
  intro J
  have := pair_before_prob hg hb J
  change IsProbabilityMeasure (iidPaths (bathSample Γ β J d) l)
  infer_instance

theorem data_on_pairs (β : ℝ) (w : Fin m → Fin d) (n l : ℕ) :
    Measurable (fun z : Sample n × BathDraw n d l => panelData β w z.2) :=
  (panel_data_meas β w n l).comp (f:=@Prod.snd (Sample n) (BathDraw n d l)) measurable_snd

def measuredPush {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] {v : A → B} (m : Measurable v) :
    ProbabilityMeasure B := ⟨μ.map v,((Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance)⟩

def physicalDataLaw (hg : 0 ≤ Γ) (hb : 0 < β) (w : Fin m → Fin d) (l n : ℕ) :
    ProbabilityMeasure (BatchData l d) :=
  measuredPush ((disorder n) ⊗ₘ sampledBathKernel hg hb n d l) (data_on_pairs β w n l)

theorem data_law_identity [NeZero l] (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (w : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ) (b : ∀ x, |F x| ≤ 1) :
    (∫ z, dataResponse β F z ∂(physicalDataLaw hg hb w l n).toMeasure) =
      sampledReading Γ β n w F l := by
  have h := data_on_pairs β w n l
  have j : Tame (dataResponse (l:=l) β F) :=
    ⟨(data_continuous β F).measurable,1,fun z => gram_reading_cap (dataGram β z,fun i => F (dataPanel z i))⟩
  rw [physicalDataLaw,measuredPush,ProbabilityMeasure.coe_mk,integral_map h.aemeasurable j.1.aestronglyMeasurable,
    Measure.integral_compProd (tame_int (pair_tame j h))]
  simp only [data_response_exact hb hn w _ F b]
  rfl

-- REPORTS
end SK
end
end
#check SK.block_part_e
#print axioms SK.block_part_e
#check SK.block_part_f
#print axioms SK.block_part_f
#check SK.block_part_g
#print axioms SK.block_part_g
#check SK.block_part_j
#print axioms SK.block_part_j
#check SK.panel_data_meas
#print axioms SK.panel_data_meas
#check SK.data_on_pairs
#print axioms SK.data_on_pairs
#check SK.data_law_identity
#print axioms SK.data_law_identity
