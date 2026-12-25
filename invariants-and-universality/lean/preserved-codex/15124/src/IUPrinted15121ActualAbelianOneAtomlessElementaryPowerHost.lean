import IUPrinted15121ActualAffinePowerElementaryByFiniteSupportPermutation
import Mathlib.Order.Atoms
import Mathlib.Order.Preorder.Finite

open FirstOrder Module
open scoped Cardinal BigOperators

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A] [Finite A] [Nonempty A]

theorem actual_atomless_nontrivial_boolean_infinite {B : Type u} [BooleanAlgebra B]
    [Nontrivial B] (ha : ∀ b : B, ¬ IsAtom b) : Infinite B := by
  by_contra h
  let _ : Finite B := not_infinite_iff_finite.1 h
  let _ : WellFoundedLT B := Finite.wellFounded_of_trans_of_irrefl (· < ·)
  obtain ⟨b,hb⟩ := IsAtomic.exists_atom (α := B)
  exact ha b hb

private theorem actual_pointed_roster_embedding {I J : Type u} (h : #I ≤ #J)
    (i : I) (j : J) : ∃ e : I ↪ J, e i = j := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def I J).1 h
  exact ⟨e.trans (Equiv.swap (e i) j).toEmbedding,Equiv.swap_apply_left (e i) j⟩

/-- The abelian arm of L2363. One fixed atomless host receives all
eligible atomless-power guests by actual original-language elementary
embeddings. The coefficient support action, not an assertion of model
completeness for the power theory, proves elementarity. -/
theorem actual_abelian_one_atomless_elementary_power_host
    {T : Set (Equation σ)} (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hδ : ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b)
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ D : BooleanCarrier.{u}, #D.Carrier = κ ∧ #(BooleanPower D.Carrier A) ≤ κ ∧
      (∀ d : D.Carrier, ¬ IsAtom d) ∧
      ∀ (B : Type u) [BooleanAlgebra B] [Nontrivial B],
        (∀ b : B, ¬ IsAtom b) → #B ≤ κ →
          Nonempty (BooleanPower B A ↪ₑ[σ.actualFirstOrderLanguage] BooleanPower D.Carrier A) := by
  classical
  obtain ⟨D,bi,hD,hNt,hSplit⟩ := ActualAtomlessBase.actual_atomless_boolean_base_at_cardinal κ hκ
  let _ : BooleanAlgebra D := bi
  let _ : Nontrivial D := hNt
  let C : BooleanCarrier.{u} := {Carrier := D,instBoolean := bi,instNontrivial := hNt}
  have hAt (a : D) : ¬ IsAtom a := fun ha => by
    obtain ⟨b,hb,hlt⟩ := hSplit a ha.1
    exact hb (ha.2 b hlt)
  refine ⟨C,hD,booleanPower_card_le_infinite κ hκ hD.le,hAt,?_⟩
  cases subsingleton_or_nontrivial A with
  | inl hSub =>
    let _ : Subsingleton A := hSub
    intro B _ _ _ _
    obtain ⟨p,_⟩ := StonePoint.point_of_nonzero (show (⊤ : B) ≠ ⊥ from top_ne_bot)
    let f : Hom σ (BooleanPower B A) (BooleanPower D A) :=
      BooleanPower.compose BooleanPower.constHom (BooleanPower.evalHom p)
    have hInj : Function.Injective f.toFun := fun x y _ =>
      LocallyConstant.ext (fun q => Subsingleton.elim (x q) (y q))
    have hSurj : Function.Surjective f.toFun := fun y =>
      ⟨LocallyConstant.const (StonePoint B) (Classical.choice ‹Nonempty A›),
        LocallyConstant.ext (fun q => Subsingleton.elim _ (y q))⟩
    exact ⟨(actualOrdinaryEquiv f ⟨hInj,hSurj⟩).toElementaryEmbedding⟩
  | inr hNon =>
    let _ : Nontrivial A := hNon
    let z := Classical.choice ‹Nonempty A›
    obtain ⟨grp,hf⟩ := ActualDifferenceTerm.actual_affine_coefficients_of_modular_zero_total_commutator
      hA hT hδ z
    let _ : AddCommGroup A := grp
    let e := AddMonoid.exponent A
    let _ : Module (ZMod e) A := ActualAffineCoefficient.actualExponentModule A
    have he : e ≠ 0 := ActualAffineCoefficient.actualExponent_nonzero A
    let _ : NeZero e := ⟨he⟩
    choose c f h using hf
    let fL (p : σ.Op) (i : Fin (σ.arity p)) : A →ₗ[ZMod e] A :=
      ActualAffineCoefficient.actualAffineCoeffLinearMap (f p i)
    obtain ⟨d,hOne⟩ := ActualAffineCoefficient.infinite_boolean_coefficient_basis_at_top
      (B := D) (e := e) (hD.symm ▸ hκ) he
    intro B _ _ ha hB
    let _ : Infinite B := actual_atomless_nontrivial_boolean_infinite ha
    obtain ⟨b,hBOne⟩ := ActualAffineCoefficient.infinite_boolean_coefficient_basis_at_top
      (B := B) (e := e) (Cardinal.aleph0_le_mk B) he
    obtain ⟨i,hi⟩ := actual_pointed_roster_embedding (hB.trans hD.ge) (⊤ : B) (⊤ : D)
    exact ⟨ActualAffineCoefficient.actual_affine_boolean_power_elementary_embedding
      b d i ⊤ ⊤ hBOne hOne hi c fL h⟩

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_abelian_one_atomless_elementary_power_host
