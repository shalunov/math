import IUPrinted15121ActualCRTCommonCoefficientBasisPreservesOne
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Exponent

open Module Set

namespace InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

universe u v
noncomputable section

variable {B : Type u} [BooleanAlgebra B]

private theorem stonePoint_mem_ext {p q : StonePoint B} (h : ∀ a, p.mem a ↔ q.mem a) : p = q := by
  have hm : p.mem = q.mem := funext (fun a => propext (h a))
  cases p
  cases q
  cases hm
  rfl

theorem finite_stone_points [Finite B] : Finite (StonePoint B) := by
  classical
  let code (p : StonePoint B) (a : B) : Bool := decide (p.mem a)
  apply Finite.of_injective code
  intro p q h
  apply stonePoint_mem_ext
  intro a
  exact (decide_eq_true_iff.symm.trans (Iff.of_eq
    (congrArg (fun b : Bool => b = true) (congrFun h a)))).trans decide_eq_true_iff

theorem finite_stone_discrete [Finite B] : DiscreteTopology (StonePoint B) := by
  classical
  apply discreteTopology_iff_isOpen_singleton.2
  intro p
  let U (a : B) := if p.mem a then StonePoint.basic a else (StonePoint.basic a)ᶜ
  have hn : {p} = ⋂ a, U a := by
    ext q
    simp only [Set.mem_singleton_iff,Set.mem_iInter]
    constructor
    · intro he a
      subst q
      by_cases h : p.mem a
      · simpa only [U,ite_eq_left h,StonePoint.basic,Set.mem_setOf_eq,Set.mem_compl_iff] using h
      · simpa only [U,ite_eq_right h,StonePoint.basic,Set.mem_setOf_eq,Set.mem_compl_iff] using h
    · intro h
      apply stonePoint_mem_ext
      intro a
      by_cases hp : p.mem a
      · have hq : q.mem a := by simpa only [U,ite_eq_left hp,StonePoint.basic,Set.mem_setOf_eq,Set.mem_compl_iff] using h a
        exact ⟨fun _ => hp,fun _ => hq⟩
      · have hq : ¬ q.mem a := by simpa only [U,ite_eq_right hp,StonePoint.basic,Set.mem_setOf_eq,Set.mem_compl_iff] using h a
        exact ⟨fun q => (hq q).elim,fun q => (hp q).elim⟩
  rw [hn]
  apply isOpen_iInter_of_finite
  intro a
  by_cases h : p.mem a
  · simpa only [U,ite_eq_left h] using StonePoint.basic_open a
  · simpa only [U,ite_eq_right h] using (StonePoint.basic_clopen a).1.isOpen_compl

private def addFirstCoordinate {I : Type u} (R : Type v) [CommRing R] [DecidableEq I] (p : I) :
    (I → R) ≃ₗ[R] (I → R) where
  toFun g x := if x = p then g x else g x + g p
  invFun g x := if x = p then g x else g x - g p
  left_inv g := by
    funext x
    by_cases hx : x = p
    · subst x
      simp
    · simp [hx]
  right_inv g := by
    funext x
    by_cases hx : x = p
    · subst x
      simp
    · simp [hx]
  map_add' f g := by
    funext x
    by_cases hx : x = p
    · simp [hx]
    · simp only [hx,ite_false,Pi.add_apply]
      exact add_add_add_comm _ _ _ _
  map_smul' r f := by
    funext x
    by_cases hx : x = p
    · simp [hx]
    · simp only [hx,ite_false,Pi.smul_apply,smul_add,RingHom.id_apply]

/-- Over the finite Boolean base use its actual Stone points as the
common coefficient basis index, with one column replaced by 1. -/
theorem finite_boolean_coefficient_basis_with_one {R : Type v} [CommRing R] [Nontrivial B] [Finite B] :
    ∃ b : Basis (StonePoint B) R (LocallyConstant (StonePoint B) R), ∃ p, b p = 1 := by
  classical
  let _ : Finite (StonePoint B) := finite_stone_points
  let _ : Fintype (StonePoint B) := Fintype.ofFinite _
  let _ : DiscreteTopology (StonePoint B) := finite_stone_discrete
  obtain ⟨p,_⟩ := StonePoint.point_of_nonzero (show (⊤ : B) ≠ ⊥ from top_ne_bot)
  let f := LocallyConstant.coeFnₗ (X := StonePoint B) (Y := R) R
  let upto : LocallyConstant (StonePoint B) R ≃ₗ[R] (StonePoint B → R) :=
    LinearEquiv.ofBijective f ⟨LocallyConstant.coe_injective,
      fun x => ⟨⟨x,IsLocallyConstant.of_discrete x⟩,rfl⟩⟩
  let b := (Pi.basisFun R (StonePoint B)).map ((addFirstCoordinate R p).trans upto.symm)
  refine ⟨b,p,?_⟩
  apply upto.injective
  change upto (upto.symm ((addFirstCoordinate R p) ((Pi.basisFun R (StonePoint B)) p))) = upto 1
  rw [upto.apply_symm_apply,Pi.basisFun_apply]
  funext x
  change (if x = p then Pi.single (M := fun _ => R) p (1 : R) x else
    Pi.single (M := fun _ => R) p (1 : R) x + Pi.single (M := fun _ => R) p (1 : R) p) = 1
  by_cases hx : x = p
  · subst x
    simp
  · simp [hx]

/-- The coefficient module on the *same* finite additive group uses
its genuine exponent. Every original additive endomorphism is
linear for this module, not just equivariant on generators. -/
def actualExponentModule (A : Type u) [AddCommGroup A] :
    Module (ZMod (AddMonoid.exponent A)) A :=
  AddCommGroup.zmodModule (fun x : A => AddMonoid.exponent_nsmul_eq_zero x)

theorem actualExponent_nonzero (A : Type u) [AddCommGroup A] [Finite A] :
    AddMonoid.exponent A ≠ 0 := AddMonoid.exponent_ne_zero_of_finite

theorem actualExponent_gt_one (A : Type u) [AddCommGroup A] [Finite A] [Nontrivial A] :
    1 < AddMonoid.exponent A := AddMonoid.one_lt_exponent

def actualAffineCoeffLinearMap {A : Type u} [AddCommGroup A] (f : A →+ A) :
    let _ := actualExponentModule A
    A →ₗ[ZMod (AddMonoid.exponent A)] A :=
  let _ := actualExponentModule A
  f.toZModLinearMap _

@[simp] theorem actualAffineCoeffLinearMap_apply {A : Type u} [AddCommGroup A]
    (f : A →+ A) (a : A) : actualAffineCoeffLinearMap f a = f a := rfl

end
end InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.finite_boolean_coefficient_basis_with_one
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.actualExponentModule
