module
public import SKRWindow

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

def physicalTrialUpper (Γ : ℝ) (hb : 0 < β) (s ε : ℝ) (n d r : ℕ)
    (u : Fin r → ClockVector) (A : Kern) (T : ℝ) :=
  ∀ (m k : ℕ) (c : LeafCode m) (t : ℕ → ℝ), t 0 = 0 → Monotone t → t k = T → t (k+1) = t k →
    ∀ (w : ℕ) (l : Fin w → Fin d) (π : Measure (Fin m)), IsProbabilityMeasure π →
    ∀ θ : ℝ, ∃ B : Matrix (Fin r) (Fin r) ℝ,
    (∀ i j, (∑ c,B c i*B c j)=cloneDynamicClockMatrix u A i j) ∧
    let D := cloneFiniteTerminalCenter hb (t k) u A
    let D₀ := cloneGroupTerminal d (probeMark hb 0) D s
    let Gfun := Sum.elim (cloneStaticField (n:=n) (R:=Fin d) β
      (trialLoad k c (fun j=>β^2*min s (t j))) (trialLoad k c (fun j=>β^2*(t j-min s (t j)))))
      (cloneDynamicField β u B c k)
    let Y := trialLoad k c (cloneCompProfile n d k β s (probeMark hb 0) D t)
    let μ := (cloneExactGroupPrior (n:=n) Γ β D₀ ε).prod π
    let b := fun p : cloneExactGroupWindow (n:=n) β D₀ ε × Fin m=>
      (n:ℝ)*θ*clone_original_actual_empirical_moment β l p.1.1
    cloneRawValue μ b (cloneActualGroupLoad β (fun p=>p.1.1) Prod.snd Y) ≤
      cloneRawValue μ b (fun j p=>Gfun j (p.1.1,p.2)) + (n:ℝ)*β^2*(Fintype.card (Fin d):ℝ)^2*ε^2/4

def physicalComparisons (Γ : ℝ) (hb : 0 < β) (N : ℕ → ℕ) (x : CloneRetained) (j : ℕ) (q : ℝ) :=
  let s := cloneActualDualRadius hb x j
  let T := splitEnd hb x j q
  let A := splitResidual hb x j q
  positiveClock A ∧ ∀ d : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (r : ℕ) (u : Fin r → ClockVector), Orthonormal ℝ u ∧
      cloneClockOne ∈ Submodule.span ℝ (Set.range u) ∧ ‖A-cloneDynamicFiniteKernel u A‖ < ε/2 ∧
    ∀ᶠ k in atTop, cloneFreeGroup (N k) (Fin d) Γ β
      (cloneExactGroupWindow β (cloneGroupTerminal d (probeMark hb 0) (cloneFiniteTerminalCenter hb T u A) s)
        ε) ≠ 0 ∧ physicalTrialUpper Γ hb s ε (N k) d r u A T

theorem physical_comparisons (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    {α : Measure ↥Band} {z : ↥Band} (v : AdmissibleTop hb (x.1 (j,j)) α z) :
    physicalComparisons Γ hb N x j z.val := by
  have p := split_residual_positive h a v
  refine ⟨p,fun d ε e => ?_⟩
  obtain ⟨r,u,o,f,b,l⟩ := finite_window_input h a j d (splitEnd hb x j z.val) e
  refine ⟨r,u,o,f,b,?_⟩
  filter_upwards [l] with k w
  refine ⟨w,?_⟩
  intro m K c t t₀ tm te tl W g π hp θ
  have s := (a.1.2.2.2.2 j).2.1
  have a' : cloneActualDualRadius hb x j ≤ t K := by rw [te]; exact le_max_left _ _
  have w' : cloneFreeGroup (N k) (Fin d) Γ β (cloneExactGroupWindow β
    (cloneGroupTerminal d (probeMark hb 0) (cloneFiniteTerminalCenter hb (t K) u
      (splitResidual hb x j z.val)) (cloneActualDualRadius hb x j)) ε) ≠ 0 := by rw [te]; exact w
  exact clone_finite_tau_group_upper (θ:=θ) hg hb s e.le (Fin.pos (i k)) K c t t₀ tm a' tl u p g π w'

-- REPORTS
end SK
end
end
#check SK.physical_comparisons
#print axioms SK.physical_comparisons
