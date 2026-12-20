module
public import SKDProduct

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

def gramPanel (hb : 0 < β) (x : Fin d → GramPoint) : PinPanel d :=
  fun p => if p.1 = p.2 then (x p.1).2 else inner ℝ (x p.1).1 (x p.2).1 • probeMark hb 0

def finiteGain (Γ : ℝ) (hb : 0 < β) (Y : GramPoint → ℝ) (l : Fin m → Fin d)
    (F : PinPanel d →ᵇ ℝ) (x : Fin d → GramPoint) : ℝ :=
  F (gramPanel hb x) * ∏ i, fieldPower Γ hb
    (Finset.univ.filter (fun a => l a = i)).card ((x i).2,gramRadius (x i),Y (x i))

theorem gain_meas (hg : 0 ≤ Γ) (hb : 0 < β) {Y : GramPoint → ℝ} (h : Measurable Y)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) : Measurable (finiteGain Γ hb Y l F) := by
  have a : Continuous (gramPanel (d:=d) hb) := by
    apply continuous_pi
    intro p
    unfold gramPanel
    split <;> fun_prop
  refine (F.continuous.comp a).measurable.mul (Finset.measurable_prod _ fun i _ => ?_)
  exact (power_cont hg hb _).measurable.comp (show Measurable
    (fun x : Fin d → GramPoint => ((x i).2,gramRadius (x i),Y (x i))) by unfold gramRadius;fun_prop)

theorem tape_gain (hg : 0 ≤ Γ) (hb : 0 < β) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    Tame (fun u : BiasTape => F (panelRead (initialPins d) u.1) * biasWord Γ hb (initialPins d) l u) :=
  tame_mul (pair_tame (r:=fun u : BiasTape => panelRead (initialPins d) u.1)
    (weight_tame F) ((panel_continuous _).measurable.comp measurable_fst))
    (bias_tame hg hb (initialPins d) l)

theorem gain_read {Y : GramPoint → ℝ} {x : GramSample} (e : decodedGram hb x)
    (Γ : ℝ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    let u := gramTape hb Y x
    F (panelRead (initialPins d) u.1) * biasWord Γ hb (initialPins d) l u =
      finiteGain Γ hb Y l F (fun i => x i.val) := by
  dsimp only [gramTape]
  unfold biasWord finiteGain
  congr 1
  · congr 1
    funext p
    simp only [panelRead,initialPins,Function.Embedding.coeFn_mk,gramBlocks,gramPanel,Fin.val_inj]
  apply Finset.prod_congr rfl
  intro i _
  unfold pinnedBias
  dsimp only
  rw [e]
  simp [gramBlocks,initialPins]

theorem head_projection (μ : Measure P) [IsProbabilityMeasure μ] (d : ℕ) :
    (iidStream μ).map (fun x (i : Fin d) => x i.val) = Measure.pi (fun _ : Fin d => μ) := by
  rw [← Measure.infinitePi_eq_pi]
  exact @Measure.map_infinitePi_infinitePi_of_inj ℕ (Fin d) (fun _ => P) _
    (fun _ => μ) _ _ Fin.val_injective

-- REPORTS
end SK
end
end
#check SK.gain_meas
#print axioms SK.gain_meas
#check SK.tape_gain
#print axioms SK.tape_gain
#check SK.gain_read
#print axioms SK.gain_read
#check SK.head_projection
#print axioms SK.head_projection
