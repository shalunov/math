import IUMarkedExhaustionGroupStock
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group
namespace InvariantsUniversality.MarkedFreeze.Submeasure
open Set Filter Function Topology TopologicalSpace
open scoped Classical
noncomputable section
universe u v
namespace Exhausted
variable (M : ExhaustionMass) {A : Type u} [Group A]
variable {B : Type v} [Group B] (f : B→*A)

def pointwiseHom : Exhausted M A→*(ℕ→A) where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl

def conjugationHom : (ℕ→B)→*MulAut (Exhausted M A) where
  toFun g :=
    { toFun := conjugate M f g
      invFun := conjugate M f g⁻¹
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        simp only [conjugate_val,Pi.inv_apply,map_inv]
        group
      right_inv := by
        intro x
        apply Subtype.ext
        funext i
        simp only [conjugate_val,Pi.inv_apply,map_inv]
        group
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext i
        simp only [conjugate_val,mul_val]
        group }
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    funext i
    change (conjugate M f 1 x).val i=x.val i
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    funext i
    change (conjugate M f (g*h) x).val i=(conjugate M f g (conjugate M f h x)).val i
    simp only [conjugate_val,Pi.mul_apply,map_mul]
    group

abbrev Acting := SemidirectProduct (Exhausted M A) (ℕ→B) (conjugationHom M f)

def ambientCoordinates : (ℕ→B)→*(ℕ→A) where
  toFun g i := f (g i)
  map_one' := funext fun _i=>f.map_one
  map_mul' g h := funext fun i=>f.map_mul (g i) (h i)

def coordinateProduct : Acting M f→*(ℕ→A) :=
  SemidirectProduct.lift (pointwiseHom M) (ambientCoordinates f) <| by
    intro g
    apply MonoidHom.ext
    intro x
    funext i
    change f (g i)*x.val i*(f (g i))⁻¹=f (g i)*x.val i*(f (g i))⁻¹
    rfl

@[simp] theorem coordinateProduct_apply (x : Acting M f) (i : ℕ) :
    coordinateProduct M f x i=x.left.val i*f (x.right i) := rfl

variable [TopologicalSpace B] [DiscreteTopology B]
local instance sequenceMetric : MetricSpace (ℕ→B) := PiNat.metricSpace
local instance sequenceComplete : CompleteSpace (ℕ→B) := PiNat.completeSpace

instance : MetricSpace (Acting M f) :=
  MetricSpace.induced SemidirectProduct.equivProd SemidirectProduct.equivProd.injective inferInstance

def actingIsometryProd : Acting M f ≃ᵢ (Exhausted M A × (ℕ→B)) :=
  { SemidirectProduct.equivProd with isometry_toFun := Isometry.of_dist_eq (fun _ _=>rfl) }

def actingHomeomorph : Acting M f ≃ₜ (Exhausted M A × (ℕ→B)) :=
  (actingIsometryProd M f).toHomeomorph

instance : CompleteSpace (Acting M f) := (actingIsometryProd M f).completeSpace

instance [Countable A] [Countable B] : SeparableSpace (Acting M f) :=
  (actingHomeomorph M f).symm.surjective.denseRange.separableSpace
    (actingHomeomorph M f).symm.continuous

instance [Countable A] [Countable B] : PolishSpace (Acting M f) := inferInstance

theorem dist_acting_def (x y : Acting M f) :
    dist x y = max (dist x.left y.left) (dist x.right y.right) := rfl

theorem acting_dist_mul_left (g x y : Acting M f) :
    dist (g*x) (g*y)=dist x y := by
  rw [dist_acting_def,dist_acting_def]
  simp only [SemidirectProduct.mul_left,SemidirectProduct.mul_right,
    dist_mul_left,piNat_dist_mul_left]
  change max (dist (conjugate M f g.right x.left) (conjugate M f g.right y.left))
    (dist x.right y.right) = _
  rw [dist_conjugate]

theorem acting_left_continuous : Continuous (SemidirectProduct.left : Acting M f→Exhausted M A) :=
  continuous_fst.comp (actingHomeomorph M f).continuous
theorem acting_right_continuous : Continuous (SemidirectProduct.right : Acting M f→(ℕ→B)) :=
  continuous_snd.comp (actingHomeomorph M f).continuous

instance : IsTopologicalGroup (Acting M f) where
  continuous_mul := by
    have ha := acting_left_continuous M f
    have hb := acting_right_continuous M f
    have hc := conjugate_continuous M f
    have hL : Continuous (fun p : Acting M f × Acting M f=>
        p.1.left * conjugate M f p.1.right p.2.left) :=
      (ha.comp continuous_fst).mul (hc.comp ((hb.comp continuous_fst).prodMk (ha.comp continuous_snd)))
    have hR : Continuous (fun p : Acting M f × Acting M f=>p.1.right*p.2.right) :=
      (hb.comp continuous_fst).mul (hb.comp continuous_snd)
    exact (actingHomeomorph M f).symm.continuous.comp (hL.prodMk hR)
  continuous_inv := by
    have ha := acting_left_continuous M f
    have hb := acting_right_continuous M f
    have hc := conjugate_continuous M f
    have hL : Continuous (fun p : Acting M f=>conjugate M f p.right⁻¹ p.left⁻¹) :=
      hc.comp (hb.inv.prodMk ha.inv)
    exact (actingHomeomorph M f).symm.continuous.comp (hL.prodMk hb.inv)

theorem coordinateProduct_continuous [TopologicalSpace A] [DiscreteTopology A] :
    Continuous (coordinateProduct M f : Acting M f→(ℕ→A)) := by
  apply continuous_pi
  intro i
  have ha := (coordinate_continuous M i).comp (acting_left_continuous M f)
  have hb := (continuous_apply i).comp (acting_right_continuous M f)
  have hf : Continuous f := continuous_of_discreteTopology
  exact ha.mul (hf.comp hb)

end Exhausted
end
end InvariantsUniversality.MarkedFreeze.Submeasure

#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.Exhausted.acting_dist_mul_left
#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.Exhausted.coordinateProduct_continuous
