module
public import SKRHierarchy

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

def physicalAt (hg : 0 ≤ Γ) (hb : 0 < β) (N : ℕ → ℕ) (ρ : ProbabilityMeasure CloneRetained)
    (x : CloneRetained) (j : ℕ) (w : GridSpace β) :=
  let D := x.1 (j,j)
  let X := shiftedMark (β^2/4) 0 D
  let s := cloneActualDualRadius hb x j
  sampledPhysical Γ hb ρ x ∧ retainedMark Γ hb D w ∧
  s ∈ Set.Icc 0 (profile Γ hb w (β/2)) ∧ positiveClock (D - s • probeMark hb 0) ∧
  HankelPositive β (fun t => cloneCanonicalLag Γ hb D t - s) ∧
  thermalStationary Γ hb D ∧
  (∀ γ ∈ Set.Ioo (1/4:ℝ) (1/2), testedSelection hg hb N x j w γ) ∧
  (∀ (α : Measure ↥Band) (_ : IsProbabilityMeasure α) z, AdmissibleTop hb D α z →
    continuumPrice Γ β X α = physicalF Γ β X →
    physicalComparisons Γ hb N x j z.val ∧
    ∃ η, touchedForward hg hb D w α z η) ∧
  (∀ d, Tendsto (fun n => panelRead (hitScan hb j d n x.1) x.1)
    atTop (𝓝 (cloneGroupTerminal d (probeMark hb 0) D s))) ∧
  (∀ d (l : Fin 2 → Fin d), l 0 ≠ l 1 → ∀ b,
    Tendsto (fun n => hitAverage hb ρ j l b n x) atTop (𝓝 s)) ∧
  ∀ d m (l : Fin m → Fin d), (empiricalFiber ρ l (physicalSplit hb x j d)).Nonempty ∧
    ∀ b, (∀ u ∈ empiricalFiber ρ l (physicalSplit hb x j d), u.val = b) →
    ∀ c, Tendsto (fun n => hitAverage hb ρ j l c n x) atTop (𝓝 b)

theorem attached_at (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    (b : retainedMark Γ hb (x.1 (j,j)) w) : physicalAt hg hb N ρ x j w := by
  obtain ⟨u,r⟩ := a.2.2.1 j
  obtain ⟨_,m,k,t⟩ := a.1.2.2.2.2 j
  refine ⟨a,b,⟨m,k.trans_eq (b.2.2.2.2 (show β/2 ∈ Set.Icc 0 β from ⟨by positivity,by linarith⟩))⟩,
    physical_split_positive h a.1 u r,t,thermal_stationary hg b.1 b.2.2.2.1,
    fun _ e => tested_selection h a b e,?_,hits_converge a.1 u r,
    fun _ l v => sampled_pair_limit h a j l v,fun _ _ l => ⟨split_fiber_nonempty h a.1 u r l,
    fun _ v => sampled_hit_limit h a j l v⟩⟩
  intro α hp z v e
  obtain ⟨η,f⟩ := construct_forward hg hb (shiftedMark (β^2/4) 0 (x.1 (j,j))) α
  have H := actual_heat_flow f v
  have p := forward_minimizer f v e.le
  refine ⟨physical_comparisons h a v,η,f,H,forward_transport f,p,moment_contact hg hb v H p,
    minimizing_top hg hb e v f,forward_stability f v e.le,
    fun _ l _ g => thermal_connected hg b v e f l g,?_⟩

  intro l l0 lz la lo
  exact selected_last_gap hg hb v H p l l0 lz la lo

theorem physical_attachment (h : GridLimit hg hb ν) :
    ∃ (N : ℕ → ℕ) (i : ∀ k, Fin (N k)) (ρ : ProbabilityMeasure CloneRetained)
      (η : ProbabilityMeasure (R102RetainedGrid β)), pairedAlong hg hb N i ρ ν 0 η ∧
    (∀ᵐ y ∂η.toMeasure, physicalAt hg hb N ρ y.1 0 y.2) ∧
    (∀ᵐ x ∂ρ.toMeasure, ∀ j, ∃ w, physicalAt hg hb N ρ x j w) ∧
    ∀ᵐ w ∂ν.toMeasure, ∃ x, physicalAt hg hb N ρ x 0 w := by
  obtain ⟨N,i,ρ,η,e⟩ := attach_grid_limit h
  have f := sampled_physical e.1
  have p : MeasureTheory.QuasiMeasurePreserving Prod.fst η.toMeasure ρ.toMeasure :=
    ⟨measurable_fst,by rw [e.2.2.1]⟩
  refine ⟨N,i,ρ,η,e,?_,?_,?_⟩
  · filter_upwards [p.ae f,paired_mark e] with y a b
    exact attached_at e.1 a b
  · filter_upwards [f] with x a
    intro j
    obtain ⟨w,v⟩ := (a.1.2.2.2.2 j).1
    exact ⟨w,attached_at e.1 a v⟩
  · filter_upwards [grid_with_common_fiber e f] with w r
    obtain ⟨x,a,_,b,_⟩ := r
    exact ⟨x,attached_at e.1 a b⟩

-- REPORTS
end SK
end
end
#check SK.attached_at
#print axioms SK.attached_at
#check SK.physical_attachment
#print axioms SK.physical_attachment
