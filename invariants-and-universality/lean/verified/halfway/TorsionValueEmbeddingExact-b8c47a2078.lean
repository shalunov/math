module
public import JointGroupsEmbedSmallDivisibleExact
public import CoordinatePrimaryAssemblyExact
public import SuccessiveRootsDivisibleExact
public import LevelDivisionBorelOperationsExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators LevelDivision.Code LevelDivision Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

theorem finitelySupported_divisible {I D : Type} [AddCommGroup D]
    (hD : DivisibleAbelian D) : DivisibleAbelian (I →₀ D) := by
  intro m hm x
  let f (a : D) := if a = 0 then 0 else (hD m hm a).choose
  have h0 : f 0 = 0 := by simp [f]
  have hf (a : D) : m • f a = a := by
    by_cases ha : a=0
    · simp [f,ha]
    · unfold f
      rw [ite_eq_right ha]
      exact (hD m hm a).choose_spec
  refine ⟨x.mapRange f h0,?_⟩
  ext i
  rw [Finsupp.smul_apply,Finsupp.mapRange_apply,hf]

theorem torsionValues_divisible (I : Type) : DivisibleAbelian (TorsionValues I) :=
  finitelySupported_divisible circle_divisible

theorem rational_component_zero_of_torsion {I : Type} {x : I →₀ ULift RationalDivisibleAtom}
    {m : ℕ} (hm : 0 < m) (hx : m • x = 0) (i : I) : (x i).down.1 = 0 := by
  have e := congrArg (fun z : I →₀ ULift RationalDivisibleAtom => (z i).down.1) hx
  rw [Finsupp.smul_apply,Finsupp.zero_apply] at e
  change m • ((x i).down.1) = 0 at e
  rw [← Nat.cast_smul_eq_nsmul ℚ] at e
  exact (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

theorem torsionValues_embedding {A : Type} [AddCommGroup A] {k : Cardinal.{0}}
    (hA : #A ≤ k) (ht : IsTorsionPositive A) :
    ∃ e : A →+ TorsionValues k.ord.ToType, Injective e := by
  obtain ⟨f,hf⟩ := embeds_small_divisible A hA
  let π : ULift RationalDivisibleAtom →+ RationalCircle := ⟨⟨fun q => q.down.2,rfl⟩,fun _ _ => rfl⟩
  let E := (Finsupp.mapRange.addMonoidHom π).comp f
  refine ⟨E,?_⟩
  intro a b h
  apply hf
  apply Finsupp.ext
  intro i
  obtain ⟨m,hm,ha⟩ := ht a
  obtain ⟨n,hn,hb⟩ := ht b
  have e₀ := rational_component_zero_of_torsion hm (show m • f a = 0 by rw [← map_nsmul,ha,map_zero]) i
  have e₁ := rational_component_zero_of_torsion hn (show n • f b = 0 by rw [← map_nsmul,hb,map_zero]) i
  apply ULift.ext
  apply Prod.ext (e₀.trans e₁.symm)
  exact congrArg (fun z : TorsionValues k.ord.ToType => z i) h

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.torsionValues_embedding
