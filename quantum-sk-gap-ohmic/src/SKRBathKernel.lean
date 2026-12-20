module
public import SKRBatch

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

variable {l : ℕ} {J : Sample n}

variable {F : (Fin m → Rail (n+1)) → ℝ}

theorem deleted_meas (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) :
    Measurable (deletedGibbs (n:=n) Γ β) := by
  have := free_prob hg hb n
  have m : Measurable (fun x : Sample n × History n => Real.exp (bathAction β x.1 x.2)) :=
    ((G_joint β n).const_mul (cavityAmp n)).exp
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [deletedGibbs,reweight,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hS]
  exact (m.stronglyMeasurable.integral_prod_right' (ν:=freeLoops n Γ β)).measurable.inv.ennreal_ofReal.mul
    m.ennreal_ofReal.lintegral_prod_right'

theorem pair_meas (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) :
    Measurable (unweightedPair (n:=n) Γ β) := by
  have := free_prob hg hb 1
  let κ : Kernel (Sample n) (History n) := ⟨deletedGibbs Γ β,deleted_meas hg hb n⟩
  have : IsMarkovKernel κ := ⟨fun J => (restore_positive hg hb J 0).1⟩
  have e := (κ.prod (Kernel.const (Sample n) (freeLoops 1 Γ β))).measurable
  convert e using 1
  funext J
  rw [Kernel.prod_apply,Kernel.const_apply]
  rfl

theorem sequence_meas {T : Type} [MeasurableSpace T] {v : T → Measure P}
    (u : Measurable v) (p : ∀ t, IsProbabilityMeasure (v t)) (l : ℕ) :
    Measurable (fun t => iidPaths (v t) l) := by
  have (t : T) : IsProbabilityMeasure (iidPaths (v t) l) := inferInstance
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨S,hS,rfl⟩
  simp only [iidPaths,Measure.pi_pi]
  exact Finset.measurable_fun_prod _ fun i _ =>
    (Measure.measurable_coe (show MeasurableSet (S i) from hS i (mem_univ _))).comp u

def sampledBathKernel (hg : 0 ≤ Γ) (hb : 0 < β) (n m l : ℕ) : Kernel (Sample n) (BathDraw n m l) :=
  ⟨fun J => iidPaths (bathSample Γ β J m) l,by
    have := pair_before_prob hg hb (n:=n)
    exact sequence_meas (sequence_meas (pair_meas hg hb n) this m) (fun _ => inferInstance) l⟩

-- REPORTS
end SK
end
end
#check SK.deleted_meas
#print axioms SK.deleted_meas
#check SK.pair_meas
#print axioms SK.pair_meas
#check SK.sequence_meas
#print axioms SK.sequence_meas
