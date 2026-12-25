import Cube
import Fusion
import Flat
import Nonflat
import Dichotomy
import Relative

/-!
Least-Supports, Lemma 2.5.3 (ls:injective). The two actual column types are
given at the end. The common proof works for any nonempty countable type
whose finite case is a singleton.
-/

open Set Function Filter TopologicalSpace

namespace LS

variable {J : Type} [Countable J] [Nonempty J]
variable {Y : Type*} [TopologicalSpace Y]

theorem continuous_case [T2Space Y] (hJ : Finite J → Subsingleton J)
    (f : X J → Y) (hf : Continuous f) : Conclusion f := by
  rcases dichotomy hJ f with ⟨U,hU,h⟩ | ⟨U,hU,h⟩
  · exact fusion hf hJ (flat_plan hf hU h).some
  · exact fusion hf hJ (nonflat_plan hf hU h).some

variable [MeasurableSpace Y] [BorelSpace Y]

/-- One and the same map witnesses the reduction and the range dichotomy. -/
theorem constant_or_injective [SecondCountableTopology Y] [T2Space Y]
    (hJ : Finite J → Subsingleton J) (f : X J → Y) (hf : Measurable f) :
    ∃ g : X J → X J, Continuous g ∧ Injective g ∧
      (∀ x y, P (g x) (g y) ↔ P x y) ∧
      ((∃ y, ∀ z ∈ range g, f z = y) ∨ (ContinuousOn f (range g) ∧ InjOn f (range g))) :=
  borel_of_continuous f hf (continuous_case hJ)

omit [Countable J] [Nonempty J] in
/-- P is precisely finite disagreement of whole cells, separately in each column. -/
theorem P_iff (x y : X J) : P x y ↔ ∀ j, {m | x (j,m) ≠ y (j,m)}.Finite := by
  unfold P
  simp only [← Nat.cofinite_eq_atTop, eventually_cofinite]

abbrev OneColumn := ↥({0} : Set ℕ)

variable [PolishSpace Y]

/-- Lemma 2.5.3 for the literal singleton of column indices. -/
theorem ls_injective_one (f : X OneColumn → Y) (hf : Measurable f) :
    ∃ g : X OneColumn → X OneColumn, Continuous g ∧ Injective g ∧
      (∀ x y, P (g x) (g y) ↔ P x y) ∧
      ((∃ y, ∀ z ∈ range g, f z = y) ∨ (ContinuousOn f (range g) ∧ InjOn f (range g))) :=
  constant_or_injective (fun _ => inferInstance) f hf

/-- Lemma 2.5.3 for countably infinitely many columns. -/
theorem ls_injective_omega (f : X ℕ → Y) (hf : Measurable f) :
    ∃ g : X ℕ → X ℕ, Continuous g ∧ Injective g ∧
      (∀ x y, P (g x) (g y) ↔ P x y) ∧
      ((∃ y, ∀ z ∈ range g, f z = y) ∨ (ContinuousOn f (range g) ∧ InjOn f (range g))) :=
  constant_or_injective (fun _ => (_root_.not_finite ℕ).elim) f hf

end LS
