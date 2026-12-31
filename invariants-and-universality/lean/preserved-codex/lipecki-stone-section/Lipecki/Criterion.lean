import Lipecki.Support

/-! The precise section criterion and the counterexample on the printed algebras. -/
open Set Filter Topology
noncomputable section
namespace Lipecki
open MeasureTheory TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {q : C(Y,X)} {s : C(X,Y)} {μ : Charge X} {ν τ σ : Charge Y} {x : X}

theorem section_of_extreme_dirac [TotallySeparatedSpace X] [CompactSpace Y]
    [ZeroDimensionalSpace Y] (F : X → Charge Y) (c : Continuous F)
    (e : ∀ x : X, ExtremeLift q (dirac x) (F x)) :
    ∃ s : C(X,Y), Function.RightInverse s q := by
  choose s hs using fun x => extreme_point (e x)
  have r (x : X) := base_identified (e x).1 (hs x)
  have v : Continuous s := by
    apply isTopologicalBasis_isClopen.continuous_iff.mpr
    intro U u
    let V : Clopens Y := ⟨U,u⟩
    let f := fun x => F x (flag V)
    have a : Continuous f := (WeakDual.eval_continuous _).comp c
    have l : s ⁻¹' U = f ⁻¹' Set.Ioi (0 : ℝ) := by
      ext x
      change s x ∈ U ↔ 0 < F x (flag V)
      rw [hs x V]
      by_cases b : s x ∈ U
      · rw [flag_one (U:=V) b]
        exact iff_of_true b zero_lt_one
      rw [flag_zero (U:=V) b]
      exact iff_of_false b (lt_irrefl _)
    rw [l]
    exact isOpen_Ioi.preimage a
  exact ⟨⟨s,v⟩,r⟩

/-- For a Stone projection, a simultaneous weak-star continuous, positive
linear, extreme-preserving extension exists exactly when the projection splits. -/
theorem section_criterion [TotallySeparatedSpace X] [CompactSpace Y] [ZeroDimensionalSpace Y]
    (q : C(Y,X)) :
    (∃ T : Charge X →L[ℝ] Charge Y, ∀ μ, Positive μ → ExtremeLift q μ (T μ)) ↔
      ∃ s : C(X,Y), Function.RightInverse s q := by
  constructor
  · rintro ⟨T,v⟩
    exact section_of_extreme_dirac (T ∘ dirac) (T.continuous.comp dirac_continuous)
      (fun x => v _ (dirac_positive x))
  rintro ⟨s,r⟩
  exact ⟨push s,fun _ h => push_extreme r h⟩

end Lipecki

namespace Lipecki

theorem after_prop_4_6 :
    ¬∃ T : Charge X →L[ℝ] Charge S, ∀ μ, Positive μ → ExtremeLift p μ (T μ) :=
  fun h => no_section ((section_criterion p).mp h)

end Lipecki
