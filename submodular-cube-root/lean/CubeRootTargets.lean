import CubeRootModel
namespace CubeRoot

def theorem1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f : X n → ℝ, Target f →
    ∃ w : X n → ℝ, (∀ E, 0 ≤ w E) ∧
      ∀ A, f A ≤ cover w A ∧ cover w A ≤ 9 * root n * f A

def Learn {K : Type} (M : Model K) : Prop :=
  ∃ F : Fitter K, PolyFit M F 81 ∧
    ∀ n : ℕ, 1 ≤ n → ∀ f : X n → ℝ, Target f →
    ∀ D : Law n, ∀ y : X n → K, Labels M D f y →
    ∀ ε η : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 → η ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ m : ℕ, samples n ε η ≤ m →
      1 - η ≤ iidProb D m (fun s =>
        let h := evalCover M (F n (labeled y s))
        let g := fun A => h A / (99 * (k n : ℝ))
        1 - ε ≤ prob D (fun A => g A ≤ f A ∧ f A ≤ 121 * (k n : ℝ) * g A))

def theorem2 : Prop := SampleOrder ∧ Learn exactReal ∧ Learn rationalBits

def theorem3 : Prop :=
  AtRate HardCoverage ∧
  (∀ p, PolynomialBound p → AtRate (fun n => HardSketch n (p n))) ∧
  (∀ p, PolynomialBound p → AtRate (fun n => HardLearning n (p n)))

end CubeRoot
