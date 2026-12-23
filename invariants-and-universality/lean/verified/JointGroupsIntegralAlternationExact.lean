module
public import JointGroupsExteriorWordExact

@[expose] public section
open scoped Cardinal BigOperators
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def signedExteriorToTensor {A : Type u} [AddCommGroup A] {r : ℕ} :
    ExteriorPowerCode A r →+ MultiTensorPower A r :=
  liftExterior universalMultiTensor.alternatization

theorem signedExteriorToTensor_on_generators {A : Type u} [AddCommGroup A] {r : ℕ}
    (x : Fin r → A) :
    signedExteriorToTensor (universalExterior x) =
      ∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • universalMultiTensor (x ∘ σ) := by
  rw [signedExteriorToTensor,liftExterior_on,MultilinearMap.alternatization_apply]
  rfl

theorem signedExteriorToTensor_injective (A : Type u) [AddCommGroup A] (r : ℕ) :
    Function.Injective (signedExteriorToTensor (A:=A) (r:=r)) := by
  let W := ExteriorPowerCode A r
  let b := max (Cardinal.mk W) ℵ₀
  obtain ⟨f,hf⟩ := embeds_small_divisible W (le_max_left _ _ : Cardinal.mk W ≤ b)
  let c := f.toIntLinearMap.compAlternatingMap (universalExterior (A:=A) (r:=r))
  obtain ⟨t,ht⟩ := divisible_alternation_surjective c
  let F := liftMultiTensor t
  have hF : F.toIntLinearMap.compMultilinearMap
      (universalMultiTensor (A:=A) (r:=r)) = t :=
    MultilinearMap.ext (liftMultiTensor_on t)
  have h₀ : F.toIntLinearMap.compAlternatingMap universalMultiTensor.alternatization = c := by
    rw [← LinearMap.compMultilinearMap_alternatization,hF,ht]
  have h₁ : F.comp (signedExteriorToTensor (A:=A) (r:=r)) = f := by
    apply tensorQuotient_hom_ext
    intro x
    change F (signedExteriorToTensor (universalExterior x)) = f (universalExterior x)
    rw [signedExteriorToTensor,liftExterior_on]
    exact DFunLike.congr_fun h₀ x
  intro x y h
  apply hf
  exact (DFunLike.congr_fun h₁ x).symm.trans ((congrArg F h).trans (DFunLike.congr_fun h₁ y))

/-- Integral alternation (15.4.1, uni:alt). The source and target
are the actual exterior and tensor powers by their verified
universal properties. The signed map is injective, and every
alternating form into a divisible target is a signed alternation. -/
theorem integral_alternation_exact (A : Type u) [AddCommGroup A] (r : ℕ) (_hr : 2 ≤ r) :
    Function.Injective (signedExteriorToTensor (A:=A) (r:=r)) ∧
    (∀ D : Type u, ∀ [AddCommGroup D] [DivisibleBy D ℤ] (c : A [⋀^Fin r]→ₗ[ℤ] D),
      ∃ t : MultilinearMap ℤ (fun _ : Fin r => A) D, t.alternatization = c) :=
  ⟨signedExteriorToTensor_injective A r,fun _ _ _ c => divisible_alternation_surjective c⟩

#print axioms signedExteriorToTensor_on_generators
#print axioms integral_alternation_exact
end
end IU.Root.Ch17.JointGroups
