module
public import FixedAmbientDivisibleExact
public import MixedStratumAssemblyExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical LevelDivision.Code LevelDivision
open Function Set MeasureTheory SuccessiveRoots LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

theorem embedTorsion_measurable : Measurable (embedTorsion : TorsionValues CantorLex → FixedAmbient) :=
  finsupp_mapRange_measurable cantorLex_measurable_lt (fun a : RationalCircle => ((0:ℚ),a)) rfl
    (measurable_of_countable _)

theorem embedProject_of_positive_kill (x : FixedAmbient) {m : ℕ} (hm : 0 < m) (h : m • x = 0) :
    embedTorsion (projectTorsion x) = x := by
  apply Finsupp.ext
  intro i
  rw [embedTorsion_apply,projectTorsion_apply]
  have H := congrArg (fun w : FixedAmbient => (w i).1) h
  change (m : ℚ) * (x i).1 = 0 at H
  exact Prod.ext (((mul_eq_zero.mp H).resolve_left (Nat.cast_ne_zero.mpr hm.ne')).symm) rfl

theorem embedProject_multilinear_at_torsion {I : Type*} {A : I → Type}
    [∀ i, AddCommGroup (A i)]
    (f : MultilinearMap ℤ A FixedAmbient) (x : ∀ i, A i) (i : I)
    (ht : x i ∈ torsionPart (A i)) : embedTorsion (projectTorsion (f x)) = f x := by
  obtain ⟨m,hm,hx⟩ := ht
  apply embedProject_of_positive_kill (f x) hm
  have hh := f.map_update_smul x i (m : ℤ) (x i)
  rw [update_eq_self,natCast_zsmul,hx] at hh
  simpa only [natCast_zsmul] using hh.symm.trans (f.map_coord_zero i (update_self _ _ _))

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.embedProject_multilinear_at_torsion
