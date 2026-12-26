import IUCone1075
import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! The source group and the left Bernoulli shift of §10.7.5. -/
namespace IU1075.Source
open Monoid MeasureTheory InvariantsUniversality.JPCube
open scoped Classical

abbrev SL := Matrix.SpecialLinearGroup (Fin 3) ℤ

instance slCount : Countable SL :=
  Function.Injective.countable (f := fun A : SL => fun i j => A.val i j)
    fun A B e => Matrix.SpecialLinearGroup.ext A B fun i j => congrFun (congrFun e i) j

instance slInfinite : Infinite SL := by
  apply Infinite.of_injective (fun n : ℤ =>
    Matrix.SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 1 by decide) n)
  intro n m e
  have h := congrArg (fun A : SL => A.val 0 1) e
  simpa [Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply] using h

def factor (r : Cantor) : Bool → Type
  | false => Bank.F₂ ⧸ Bank.bank r
  | true => Multiplicative ℤ

instance factorGroup (r : Cantor) : ∀ i, Group (factor r i)
  | false => inferInstanceAs (Group (Bank.F₂ ⧸ Bank.bank r))
  | true => inferInstanceAs (Group (Multiplicative ℤ))

instance factorCount (r : Cantor) : ∀ i, Countable (factor r i)
  | false => Bank.quotient_count r
  | true => inferInstanceAs (Countable ℤ)

abbrev Λ (r : Cantor) := SL × CoprodI (factor r)

variable (r : Cantor)

instance coprodCount : Countable (CoprodI (factor r)) := by
  apply Function.Injective.countable (f := fun a : CoprodI (factor r) =>
    (CoprodI.Word.equiv a).toList)
  exact fun _ _ e => CoprodI.Word.equiv.injective (CoprodI.Word.ext e)

abbrev normalSL : Subgroup (Λ r) := (MonoidHom.snd SL (CoprodI (factor r))).ker

def slEquiv : SL ≃* normalSL r where
  toFun A := ⟨(A,1),rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (show p.val.2 = 1 from p.property).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (one_mul _).symm)

instance slNormalInfinite : Infinite (normalSL r) :=
  Infinite.of_injective (slEquiv r) (slEquiv r).injective

instance lambdaInfinite : Infinite (Λ r) :=
  Infinite.of_injective (normalSL r).subtype Subtype.val_injective

abbrev Ω := Λ r → unitInterval

noncomputable def law : Measure (Ω r) :=
  Measure.infinitePi fun _ => volume

instance probability : IsProbabilityMeasure (law r) := by unfold law; infer_instance

scoped instance shift : MulAction (Λ r) (Ω r) where
  smul g x i := x (g⁻¹ * i)
  one_smul x := funext fun i => congrArg x (by rw [inv_one, one_mul])
  mul_smul g h x := funext fun i => congrArg x (by rw [mul_inv_rev, mul_assoc])

theorem shift_eq (g : Λ r) :
    (fun x : Ω r => g • x) =
    ⇑(MeasurableEquiv.piCongrLeft (fun _ => unitInterval) (Equiv.mulLeft g)) := by
  funext x i
  change x (g⁻¹ * i) = (Equiv.mulLeft g).piCongrLeft (fun _ => unitInterval) x i
  simp [Equiv.piCongrLeft]

scoped instance measurableShift : MeasurableConstSMul (Λ r) (Ω r) :=
  ⟨fun g => by rw [shift_eq]; exact MeasurableEquiv.measurable _⟩

scoped instance invariant : SMulInvariantMeasure (Λ r) (Ω r) (law r) where
  measure_preimage_smul g s hs := by
    rw [← Measure.map_apply (measurable_const_smul g) hs, shift_eq]
    exact congrArg (fun m : Measure (Ω r) => m s)
      (Measure.infinitePi_map_piCongrLeft (X := fun _ : Λ r => unitInterval)
        (fun _ => volume) (Equiv.mulLeft g))

theorem normal : (normalSL r).Normal := inferInstance

theorem free_ae : ∀ᵐ x ∂law r, ∀ g : Λ r, g • x = x → g = 1 := by
  refine ae_all_iff.mpr fun g => ?_
  by_cases hg : g = 1
  · exact Filter.Eventually.of_forall fun _ _ => hg
  let p : Ω r → unitInterval × unitInterval := fun x => (x 1, x g)
  have mp : Measurable p := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have h : (law r).map p (Set.diagonal unitInterval) = 0 := by
    rw [show (law r).map p = (volume : Measure unitInterval).prod volume from
      Measure.infinitePi_map_eval_prod (P := fun _ : Λ r => (volume : Measure unitInterval))
        (Ne.symm hg), Measure.prod_apply measurableSet_diagonal]
    simp [Set.diagonal, Set.preimage]
  rw [Measure.map_apply mp measurableSet_diagonal] at h
  apply (measure_eq_zero_iff_ae_notMem.mp h).mono
  intro x hx e
  have : x (g⁻¹ * g) = x g := congrFun e g
  rw [inv_mul_cancel] at this
  exact (hx this).elim

end IU1075.Source
