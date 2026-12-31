import Lipecki.Traces

/-! Charges are represented on the actual weak dual of continuous functions.
Agreement is required on base clopens. -/
open Set Filter Topology
noncomputable section
namespace Lipecki
open MeasureTheory TopologicalSpace

abbrev Charge (Z : Type*) [TopologicalSpace Z] := WeakDual ℝ C(Z,ℝ)
variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

def dirac (z : Z) : Charge Z := StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ z)

@[simp] theorem dirac_apply (z : Z) (f : C(Z,ℝ)) : dirac z f = f z := rfl

theorem dirac_continuous : Continuous (dirac : Z → Charge Z) :=
  WeakDual.continuous_of_continuous_eval fun f => f.continuous

def Positive (μ : Charge Z) := ∀ f : C(Z,ℝ), (∀ z, 0 ≤ f z) → 0 ≤ μ f

theorem dirac_positive (z : Z) : Positive (dirac z) :=
  fun _ h => h z

theorem Positive.mono {μ : Charge Z} (h : Positive μ) {f g : C(Z,ℝ)}
    (k : ∀ z, f z ≤ g z) : μ f ≤ μ g := by
  have t := h (g-f) (fun z => sub_nonneg.mpr (k z))
  rw [map_sub] at t
  exact sub_nonneg.mp t

def flag (U : Clopens Z) : C(Z,ℝ) :=
  ⟨(U : Set Z).indicator (fun _ => 1),U.isClopen.continuous_indicator continuous_const⟩

theorem flag_one {U : Clopens Z} {z : Z} (a : z ∈ U) : flag U z = 1 :=
  indicator_of_mem a (fun _ => (1:ℝ))

theorem flag_zero {U : Clopens Z} {z : Z} (a : z ∉ U) : flag U z = 0 :=
  indicator_of_notMem a (fun _ => (1:ℝ))

theorem flag_nonneg (U : Clopens Z) (z : Z) : 0 ≤ flag U z := by
  by_cases a : z ∈ U
  · rw [flag_one a];exact zero_le_one
  rw [flag_zero a]

theorem flag_le_one (U : Clopens Z) (z : Z) : flag U z ≤ 1 := by
  by_cases a : z ∈ U
  · rw [flag_one a]
  rw [flag_zero a];exact zero_le_one

def Extends (q : C(W,Z)) (μ : Charge Z) (ν : Charge W) :=
  ∀ U : Clopens Z, ν ((flag U).comp q) = μ (flag U)

def IsLift (q : C(W,Z)) (μ : Charge Z) (ν : Charge W) :=
  Positive ν ∧ ∀ f : C(Z,ℝ), ν (f.comp q) = μ f

theorem IsLift.extends {q : C(W,Z)} {μ : Charge Z} {ν : Charge W} (h : IsLift q μ ν) :
    Extends q μ ν := fun U => h.2 (flag U)

theorem Extends.mass {q : C(W,Z)} {μ : Charge Z} {ν : Charge W} (h : Extends q μ ν) :
    ν 1 = μ 1 := by
  have e : flag (⊤ : Clopens Z) = 1 := by
    ext z
    exact flag_one (U:=⊤) (show z ∈ (univ : Set Z) from mem_univ _)
  have t := h ⊤
  rw [e] at t
  exact t

def evenTest : C(S,ℝ) := flag ⟨evenClopen,even_clopen⟩

theorem evenTest_even (n : ℕ) : evenTest (atom (index true n)) = 1 := by
  apply flag_one
  exact tag_index _ _

theorem evenTest_odd (n : ℕ) : evenTest (atom (index false n)) = 0 := by
  apply flag_zero
  change tag (index false n) ≠ true
  simp

theorem dirac_limit : Tendsto (fun n => dirac (point n)) atTop (𝓝 (dirac infinity)) :=
  (dirac_continuous.tendsto _).comp point_limit

end Lipecki
