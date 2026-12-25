import CoverageExact
import LowerExact
import Cost

/-!
# The numbered statements

`theorem1` and `theorem3` are the original declarations in CubeRootTargets.
The arithmetic time statements below fix the algorithms in advance.
They refer to the indexed operation schedules in RunBlock, RunSample and Cost.
The separate finite stack language in CubeRootModel has its own predicate
`Machine.Runs`. No translation from the schedules to that language is assumed.
-/
noncomputable section
namespace CubeRoot

def PMAC {K : Type} (M : Model K) (F : Fitter K) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f : X n → ℝ, Target f →
  ∀ D : Law n, ∀ y : X n → K, Labels M D f y →
  ∀ ε η : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 → η ∈ Set.Ioo (0 : ℝ) 1 →
  ∀ m : ℕ, samples n ε η ≤ m →
    1 - η ≤ iidProb D m (fun s =>
      let h := evalCover M (F n (labeled y s))
      let g := fun A => h A / (99 * (k n : ℝ))
      1 - ε ≤ prob D (fun A => g A ≤ f A ∧ f A ≤ 121 * (k n : ℝ) * g A))

def RealTime : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, ∀ S : Rows ℝ n,
    let run := Run.realProgram (Machine.unary n ++ encode exactReal S)
    let out := fitReal n S
    run.1 = encode exactReal out ∧
    Cube.Fit.Bounded.AllBlocks (List.finRange n) S.get ∧
    ∀ A, (Run.predR out A).1 = evalCover exactReal out A / (99 * (k n : ℝ)) ∧
      run.2 + (Run.predR out A).2 ≤ C * (n + S.length + 1)^d

def BitTime : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, ∀ S : Rows ℚ n,
    let b := (Bits.input S).length
    let run := Run.bitProgram (Bits.input S)
    let out := fitRat n S
    run.1 = Bits.write out ∧
    Bits.realize run.1 = encode rationalBits out ∧
    Cube.Fit.Bounded.Rational.Widths b (List.finRange n) S.get ∧
    ∀ A, ((Run.predQ b S.length out A).1 : ℝ) = evalCover rationalBits out A / (99 * (k n : ℝ)) ∧
      run.2 + (Run.predQ b S.length out A).2 ≤ C * (b + 1)^d

/-- The fitting guarantee does not depend on an IID sampling promise. -/
theorem finite_fitting :
    (FitsSamples exactReal fitReal ∧ RealTime) ∧
    (FitsSamples rationalBits fitRat ∧ BitTime) := by
  refine ⟨⟨real_fit, ?_⟩, ⟨rat_fit, ?_⟩⟩
  · obtain ⟨C,d,h⟩ := Run.real_time
    refine ⟨C,d,?_⟩
    intro n S
    obtain ⟨he, hw, ht⟩ := h n S
    exact ⟨he,hw,fun A => ⟨Run.predR_value _ A,ht A⟩⟩
  · obtain ⟨C,d,h⟩ := Run.bit_time
    refine ⟨C,d,?_⟩
    intro n S
    obtain ⟨he, hw, ht⟩ := h n S
    exact ⟨he, (congrArg Bits.realize he).trans (Bits.write_eq _), hw,
      fun A => ⟨Run.predQ_value _ _ _ A,ht A⟩⟩

theorem pmac_real : PMAC exactReal fitReal := generalization real_fit
theorem pmac_rat : PMAC rationalBits fitRat := generalization rat_fit

def theorem2Indexed : Prop :=
  SampleOrder ∧
  ((FitsSamples exactReal fitReal ∧ RealTime) ∧ PMAC exactReal fitReal) ∧
  ((FitsSamples rationalBits fitRat ∧ BitTime) ∧ PMAC rationalBits fitRat)

theorem learning : theorem2Indexed :=
  ⟨sampleOrder, ⟨finite_fitting.1, pmac_real⟩, ⟨finite_fitting.2, pmac_rat⟩⟩

theorem indexed_results : theorem1 ∧ theorem2Indexed ∧ theorem3 :=
  ⟨allSets, learning, lowerBounds⟩

end CubeRoot
