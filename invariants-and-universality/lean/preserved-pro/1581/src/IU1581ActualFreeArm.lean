import IU1581ActualPathLower
import IU1581PathNaturalFunctorCore
import JointGroupsArbitraryCyclicStagesExact
import IU1581G2ReplayPhysicalExact
import IU1581G3ReplaySortedWeakExact
import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Fintype.Card
import IU1581G2ReplayAlgebraExact
import IU1581G2ReplayGradeLastExact
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.GroupTheory.Divisible
import Mathlib.Order.Zorn
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic

set_option autoImplicit false

section
set_option autoImplicit false

open scoped DirectSum TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

attribute [local instance 100] IntegralWordLie.associativeLieRing
attribute [local instance 10000] IntegralWordLie.associativeLieAlgebra

variable (I : Type u) {r : ℕ} (hr : 0 < r)

/-- The genuine last-grade inverse followed pointwise by the original physical
Magnus map. Linearity uses the actual grade and coefficient carriers, not an
intermediate commutative group instance on the group-theoretic last layer. -/
private def topGradeMagnusLinear :
    IntegralGradePiece (FreeNil I r) (r-1) →ₗ[ℤ] MagnusCoeff I (r:=r) where
  toFun z :=
    actualMagnusLast I hr
      (Additive.ofMul ((lastLayerActualGradeEquiv I r hr).symm (Additive.toMul z)))
  map_add' x y := by
    let e := (lastLayerActualGradeEquiv I r hr).symm
    change actualMagnusLast I hr (Additive.ofMul (e (Additive.toMul x * Additive.toMul y))) =
      actualMagnusLast I hr (Additive.ofMul (e (Additive.toMul x))) +
        actualMagnusLast I hr (Additive.ofMul (e (Additive.toMul y)))
    rw [map_mul e, ofMul_mul, map_add]
  map_smul' n x := by
    let e := (lastLayerActualGradeEquiv I r hr).symm
    change actualMagnusLast I hr (Additive.ofMul (e (Additive.toMul x ^ n))) =
      n • actualMagnusLast I hr (Additive.ofMul (e (Additive.toMul x)))
    rw [map_zpow e, ofMul_zpow, map_zsmul]

def readActualGradedTerminal :
    IntegralLowerGraded (FreeNil I r) →ₗ[ℤ] MagnusCoeff I (r:=r) :=
  (topGradeMagnusLinear I hr).comp
    (DirectSum.component ℤ ℕ (IntegralGradePiece (FreeNil I r)) (r-1))

theorem readActualGradedTerminal_mk (x : lastLayer I r) :
    readActualGradedTerminal I hr (gradedClass (FreeNil I r) (r-1) x) =
      actualMagnusLast I hr (Additive.ofMul x) := by
  let e := lastLayerActualGradeEquiv I r hr
  change topGradeMagnusLinear I hr
    (DirectSum.component ℤ ℕ (IntegralGradePiece (FreeNil I r)) (r-1)
      (DirectSum.lof ℤ ℕ (IntegralGradePiece (FreeNil I r)) (r-1) (Additive.ofMul (e x)))) = _
  rw [DirectSum.component.lof_self]
  change actualMagnusLast I hr (Additive.ofMul (e.symm (e x))) = _
  rw [e.symm_apply_apply]

private theorem gradedClass_last_inj (hpositive : 0 < r) :
    Function.Injective (gradedClass (FreeNil I r) (r-1)) := by
  intro x y h
  let e := lastLayerActualGradeEquiv I r hpositive
  apply e.injective
  apply Additive.ofMul.injective
  exact (DirectSum.of_injective (β := IntegralGradePiece (FreeNil I r)) (r-1)) h

private theorem gradedClass_last_one : gradedClass (FreeNil I r) (r-1) 1 = 0 :=
  map_zero ((DirectSum.of (IntegralGradePiece (FreeNil I r)) (r-1)).comp
    (gradeRead (FreeNil I r) (r-1)).toAdditive)

/-- Both existing physical reads take the same terminal coordinate of the same
associative polynomial value, through the same integral word map. -/
private theorem terminalWordRead_eq_physicalLieTop (z : IntegralFreeLie ℤ I) :
    let _ := magnusRing I hr
    physicalTerminalRead I hr (Lazard.integralLieWords I z) = (physicalLieValue I hr z).2 := by
  let _ := magnusRing I hr
  rfl

/-- On the entire integral weight-r span, reading the actual top group grade
and reading the actual tensor of the associative word polynomial agree. -/
theorem readActualGradedTerminal_compare {z : IntegralFreeLie ℤ I}
    (hz : z ∈ weightedIntegralLieSpan I (r-1)) :
    readActualGradedTerminal I hr (integralFreeLieToActualLowerGraded I r z) =
      physicalTerminalRead I hr (Lazard.integralLieWords I z) := by
  let _ := magnusRing I hr
  let P : IntegralFreeLie ℤ I →ₗ[ℤ] MagnusCoeff I (r:=r) :=
    (readActualGradedTerminal I hr).comp (integralFreeLieToActualLowerGraded I r).toLinearMap
  let Q : IntegralFreeLie ℤ I →ₗ[ℤ] MagnusCoeff I (r:=r) :=
    (physicalTerminalRead I hr).comp (Lazard.integralLieWords I).toLinearMap
  have h : weightedIntegralLieSpan I (r-1) ≤ (P-Q).ker := by
    unfold weightedIntegralLieSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    let w := WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t
    apply LinearMap.mem_ker.mpr
    change P w - Q w = 0
    apply sub_eq_zero.mpr
    change readActualGradedTerminal I hr (integralFreeLieToActualLowerGraded I r w) =
      physicalTerminalRead I hr (Lazard.integralLieWords I w)
    calc
      _ = readActualGradedTerminal I hr
            (gradedClass (FreeNil I r) (r-1) (freeNilWeightedWord I t)) :=
        congrArg (readActualGradedTerminal I hr) (integralLieToGraded_weightedGroupWord I t)
      _ = actualMagnusLast I hr (Additive.ofMul (freeNilWeightedWord I t)) :=
        readActualGradedTerminal_mk I hr (freeNilWeightedWord I t)
      _ = (physicalLieValue I hr w).2 := physicalWeightedMagnus_at_terminal I hr t
      _ = _ := (terminalWordRead_eq_physicalLieTop I hr w).symm
  have hzero := LinearMap.mem_ker.mp (h hz)
  change P z - Q z = 0 at hzero
  have hEq : P z = Q z := sub_eq_zero.mp hzero
  exact hEq

/-- All arbitrary genuine label types, every positive last degree, over the integers.
This proves injectivity of the exact natural physical map used by the §15.8.1 host construction. -/
theorem actualMagnusLast_integral_injective :
    Function.Injective (actualMagnusLast I hr) := by
  apply (injective_iff_map_eq_zero (actualMagnusLast I hr)).mpr
  intro x hx
  obtain ⟨z,hz,hpre⟩ := lastLayer_has_homogeneous_lie_preimage I r hr (Additive.toMul x)
  have hread := readActualGradedTerminal_compare I hr hz
  rw [hpre,readActualGradedTerminal_mk] at hread
  have hword : physicalTerminalRead I hr (Lazard.integralLieWords I z) = 0 := hread.symm.trans hx
  have htree : z ∈ Lazard.treeSpan (IntegralFreeLie.of ℤ) (r-1) := hz
  have hlen := integralLieWords_fixed_length I (r-1) htree
  rw [Nat.sub_add_cancel hr] at hlen
  have hz0 := Lazard.integralLieWords_homogeneous_kernel I (r-1) htree
    (physicalTerminalRead_length_kernel I hr hlen hword)
  have hzero : gradedClass (FreeNil I r) (r-1) (Additive.toMul x) = 0 := by
    rw [← hpre,hz0,map_zero]
  apply Additive.toMul.injective
  exact gradedClass_last_inj I hr (hzero.trans (gradedClass_last_one (r:=r) I).symm)

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Ch17.JointGroups

universe u

section ActualFreeLastLayerQuotient

variable (I : Type u) {r : ℕ} (hr : 0 < r)
variable (N : Subgroup (FreeNil I r)) [N.Normal]

def actualLastQuotientMap : lastLayer I r →* (FreeNil I r ⧸ N) :=
  (QuotientGroup.mk' N).comp (lastLayer I r).subtype

abbrev actualLastQuotient := (actualLastQuotientMap I N).range

@[instance_reducible]
def actualLastQuotientComm : CommGroup (actualLastQuotient I N) where
  toGroup := (inferInstance : Group ↥(actualLastQuotientMap I N).range)
  mul_comm x y := by
    let q := actualLastQuotientMap I N
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    rw [← ha,← hb,← map_mul,← map_mul]
    apply congrArg q
    apply Subtype.ext
    exact ((Subgroup.mem_center_iff.mp (lastLayer_central I hr a.property)) b.val).symm

def actualLastQuotientRead :
    let _ := actualLastQuotientComm I hr N
    Additive (lastLayer I r) →+ Additive (actualLastQuotient I N) := by
  letI := actualLastQuotientComm I hr N
  exact (actualLastQuotientMap I N).rangeRestrict.toAdditive

theorem actualLastQuotientRead_zero (x : Additive (lastLayer I r)) :
    let _ := actualLastQuotientComm I hr N
    actualLastQuotientRead I hr N x = 0 ↔ (Additive.toMul x).val ∈ N := by
  let _ := actualLastQuotientComm I hr N
  constructor
  · intro h
    apply (QuotientGroup.eq_one_iff _).mp
    exact congrArg (fun z : Additive (actualLastQuotient I N) => (Additive.toMul z).val) h
  · intro h
    exact congrArg Additive.ofMul (Subtype.ext ((QuotientGroup.eq_one_iff _).mpr h))

/-- Conditional on just the actual Magnus–Witt injection, derive the coefficient functional
for every genuine guest quotient using the standard divisible envelope, no supplied functional
or hidden central kernel axiom. The host size hypothesis is the cardinal of the quotient
itself, not of the entire group of chosen generators. -/
theorem actualFreeGuest_coefficient_exists
    (hMW : Function.Injective (actualMagnusLast I hr)) {k : Cardinal.{u}}
    (hk : Cardinal.mk (FreeNil I r ⧸ N) ≤ k) :
    ∃ F : MagnusCoeff I (r:=r) →+ SmallDivisible k,
      ∀ x : Additive (lastLayer I r),
        F (actualMagnusLast I hr x) = 0 ↔ (Additive.toMul x).val ∈ N := by
  let _ := actualLastQuotientComm I hr N
  let originalAdd : AddGroup (Additive (lastLayer I r)) := inferInstance
  let _ : AddCommGroup (Additive (lastLayer I r)) :=
    { toAddGroup := originalAdd
      add_comm := fun x y => by
        apply Additive.toMul.injective
        apply Subtype.ext
        exact ((Subgroup.mem_center_iff.mp
          (lastLayer_central I hr (Additive.toMul x).property)) (Additive.toMul y).val).symm }
  have hQ : Cardinal.mk (Additive (actualLastQuotient I N)) ≤ k :=
    (Cardinal.mk_subtype_le _).trans hk
  obtain ⟨e,he⟩ := embeds_small_divisible (Additive (actualLastQuotient I N)) hQ
  let q := (actualLastQuotientMap I N).rangeRestrict
  let read (x : Additive (lastLayer I r)) : Additive (actualLastQuotient I N) :=
    Additive.ofMul (q (Additive.toMul x))
  have hzero : read 0 = 0 :=
    congrArg (fun z : actualLastQuotient I N => Additive.ofMul z) (map_one q)
  have hadd (x y : Additive (lastLayer I r)) : read (x + y) = read x + read y :=
    congrArg (fun z : actualLastQuotient I N => Additive.ofMul z)
      (map_mul q (Additive.toMul x) (Additive.toMul y))
  let glue : Additive (lastLayer I r) →+ SmallDivisible k :=
    { toFun := fun x => e (read x)
      map_zero' := (congrArg e hzero).trans (map_zero e)
      map_add' := fun x y => (congrArg e (hadd x y)).trans (map_add e (read x) (read y)) }
  obtain ⟨F,hF⟩ := divisible_additive_extension
    (A := Additive (lastLayer I r)) (B := MagnusCoeff I (r := r)) (D := SmallDivisible k)
    (actualMagnusLast I hr) hMW glue
  refine ⟨F,fun x => ?_⟩
  rw [hF]
  change e (read x) = 0 ↔ _
  exact (((injective_iff_map_eq_zero' e).mp he) (read x)).trans
    (actualLastQuotientRead_zero I hr N x)

end ActualFreeLastLayerQuotient

end InvariantsUniversality.LastLayer1581
end

section
open scoped Cardinal
namespace InvariantsUniversality.LastLayer1581
open IU.Root.Ch17.JointGroups
universe u

/-- Terminal interface check: the exact earlier Magnus theorem supplies injectivity. -/
theorem actualFreeGuest_coefficient_kernel_original_magnus
    (I : Type u) {r : ℕ} (hr : 0 < r)
    (N : Subgroup (FreeNil I r)) [N.Normal] {k : Cardinal.{u}}
    (hk : Cardinal.mk (FreeNil I r ⧸ N) ≤ k) :
    ∃ F : MagnusCoeff I (r := r) →+ SmallDivisible k,
      ∀ x : Additive (lastLayer I r),
        F (actualMagnusLast I hr x) = 0 ↔ (Additive.toMul x).val ∈ N :=
  actualFreeGuest_coefficient_exists I hr N (actualMagnusLast_integral_injective I hr) hk

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v

section MagnusNaturality

variable {I J : Type u} {r : ℕ} (hr : 0 < r) (f : I → J)

def magnusLinearLetter : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ f

theorem magnusLinearLetter_on (i : I) : magnusLinearLetter f (colorBasis i) = colorBasis (f i) :=
  Finsupp.mapDomain_single

def magnusLinearWord : MagnusCoeff I (r:=r) →ₗ[ℤ] MagnusCoeff J (r:=r) :=
  intervalMap (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) 0 r

theorem actualRaw_cell_map {p : Block r} (z : IntervalTensor (axesFor I) p.lo.val p.hi.val) :
    rawPathMap (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) (pathCell (axesFor I) p z) =
      pathCell (axesFor J) p
        (intervalMap (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) _ _ z) := by
  funext q
  change intervalMap (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) _ _
    (pathCell (axesFor I) p z q) = _
  by_cases hq : q = p
  · subst q
    rw [pathCell_here,pathCell_here]
  · rw [pathCell_other (axesFor I) hq, pathCell_other (axesFor J) hq,map_zero]

theorem magnusRawMark_map (i : I) :
    rawPathMap (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) (magnusRawMark I (r:=r) i) =
      magnusRawMark J (f i) := by
  simp only [magnusRawMark,map_sum,actualRaw_cell_map,intervalMap_tprod,magnusLinearLetter_on]

/-- The genuine path/matrix model and coefficient linearization commute with relabeling, for
arbitrary label maps before restricting to any injectivity statement. -/
theorem magnusMark_natural (i : I) :
    contractedPathMap (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) hr
      (magnusLinearWord (r:=r) f) (magnusMarkVal I hr i) = magnusMarkVal J hr (f i) := by
  have hh := contractedPathMap_write (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) hr
    (magnusLinearWord (r:=r) f) (PiTensorProduct.tprod ℤ) (PiTensorProduct.tprod ℤ)
    (fun x => (intervalMap_tprod (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) x).symm)
    (magnusRawMark I i)
  rw [magnusTerminal_is_id I,magnusTerminal_is_id J,magnusRawMark_map] at hh
  exact hh

def magnusRingMap :
    let _ := magnusRing I hr
    let _ := magnusRing J hr
    MagnusRing I hr →ₙ+* MagnusRing J hr := by
  letI := magnusRing I hr
  letI := magnusRing J hr
  refine { toAddMonoidHom := (contractedPathMap (axesFor I) (axesFor J)
    (fun _ => magnusLinearLetter f) hr (magnusLinearWord (r:=r) f)).toAddMonoidHom
           map_mul' := ?_ }
  intro x y
  have he := contractedPathMap_mul (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) hr
    (magnusLinearWord (r:=r) f) (PiTensorProduct.tprod ℤ) (PiTensorProduct.tprod ℤ)
    (fun z => (intervalMap_tprod (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) z).symm) x y
  rw [magnusTerminal_is_id I,magnusTerminal_is_id J] at he
  exact he

def magnusGroupMap :
    let _ := magnusRing I hr
    let _ := magnusRing J hr
    OnePlus (MagnusRing I hr) →* OnePlus (MagnusRing J hr) := by
  letI := magnusRing I hr
  letI := magnusRing J hr
  exact actualOnePlusMap (magnusRingMap hr f)

theorem magnusGenerator_natural (i : I) :
    let _ := magnusRing I hr
    let _ := magnusRing J hr
    magnusGroupMap hr f (magnusGenerator I hr i) = magnusGenerator J hr (f i) := by
  let _ := magnusRing I hr
  let _ := magnusRing J hr
  apply coordinate_injective
  change contractedPathMap (axesFor I) (axesFor J) (fun _ => magnusLinearLetter f) hr
      (magnusLinearWord (r:=r) f)
      (coordinate (magnusGenerator I hr i)) = coordinate (magnusGenerator J hr (f i))
  simp only [magnusGenerator,coordinate_onePlusOfNil]
  exact magnusMark_natural hr f i

theorem magnusRepresentation_natural (x : FreeNil I r) :
    let _ := magnusRing I hr
    let _ := magnusRing J hr
    magnusGroupMap hr f (magnusRepresentation I hr x) =
      magnusRepresentation J hr (nilMap r (FreeGroup.map f) x) := by
  let _ := magnusRing I hr
  let _ := magnusRing J hr
  have H : ((magnusGroupMap hr f).comp (magnusRepresentation I hr)).comp (nilProj I r) =
    ((magnusRepresentation J hr).comp (nilMap r (FreeGroup.map f))).comp (nilProj I r) := by
      apply FreeGroup.ext_hom
      intro i
      change magnusGroupMap hr f (magnusRepresentation I hr (nilProj I r (FreeGroup.of i))) =
        magnusRepresentation J hr (nilMap r (FreeGroup.map f) (nilProj I r (FreeGroup.of i)))
      rw [nilMap_proj,FreeGroup.map.of]
      unfold magnusRepresentation
      rw [nilLift_gen,nilLift_gen]
      exact magnusGenerator_natural hr f i
  obtain ⟨w,rfl⟩ := (QuotientGroup.mk'_surjective (lower (FreeGroup I) r)) x
  exact DFunLike.congr_fun H w

theorem actualMagnusLast_natural (x : Additive (lastLayer I r)) :
    actualMagnusLast J hr
      ((lowRestrict (nilMap r (FreeGroup.map f)) (r-1)).toAdditive x) =
      magnusLinearWord (r:=r) f (actualMagnusLast I hr x) := by
  let _ := magnusRing I hr
  let _ := magnusRing J hr
  let v := (Additive.toMul x).val
  change (coordinate (magnusRepresentation J hr (nilMap r (FreeGroup.map f) v))).2 =
    magnusLinearWord (r:=r) f (coordinate (magnusRepresentation I hr v)).2
  rw [← magnusRepresentation_natural hr f v]
  rfl

end MagnusNaturality

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct BigOperators

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v

attribute [local instance] fullSegmentFintype

def freeIntegralWordFunctional {I : Type u} {D : Type v} [AddCommGroup D]
    {r : ℕ} (T : (Segment 0 r → I) → D) :
    (⨂[ℤ] _p : Segment 0 r, I →₀ ℤ) →ₗ[ℤ] D :=
  PiTensorProduct.lift ((Finsupp.linearCombination ℤ T).compMultilinearMap
    (finiteLabelWordCoefficients I))

theorem freeIntegralWordFunctional_on {I : Type u} {D : Type v} [AddCommGroup D]
    {r : ℕ} (T : (Segment 0 r → I) → D) (p : Segment 0 r → I) :
    freeIntegralWordFunctional T (PiTensorProduct.tprod ℤ (fun i => colorBasis (p i))) = T p := by
  rw [freeIntegralWordFunctional,PiTensorProduct.lift.tprod,LinearMap.compMultilinearMap_apply,
    finiteLabelWordCoefficients_marks,Finsupp.linearCombination_single,one_smul]

/-- Equality on the genuine integral free letters extends to every tensor,
via the actual finite supports of its input factors and no finite alphabet assumption. -/
theorem freeIntegralWords_ext {I : Type u} {D : Type v} [AddCommGroup D]
    {r : ℕ} {F G : (⨂[ℤ] _p : Segment 0 r, I →₀ ℤ) →ₗ[ℤ] D}
    (h : ∀ p : Segment 0 r → I,
      F (PiTensorProduct.tprod ℤ (fun i => colorBasis (p i))) =
        G (PiTensorProduct.tprod ℤ (fun i => colorBasis (p i)))) : F = G := by
  classical
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  let a := F.compMultilinearMap (PiTensorProduct.tprod ℤ)
  let b := G.compMultilinearMap (PiTensorProduct.tprod ℤ)
  let v (i : Segment 0 r) (p : I) := x i p • colorBasis p
  have hex (i : Segment 0 r) : (∑ p ∈ (x i).support, v i p) = x i := by
    simpa only [v,colorBasis,Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.sum] using
      (Finsupp.sum_single (x i))
  have hvec : (fun i => ∑ p ∈ (x i).support, v i p) = x := funext hex
  change a x = b x
  rw [← hvec,a.map_sum_finset,b.map_sum_finset]
  apply Finset.sum_congr rfl
  intro p _
  change a (fun i => x i (p i) • colorBasis (p i)) =
    b (fun i => x i (p i) • colorBasis (p i))
  rw [a.map_smul_univ,b.map_smul_univ]
  exact congrArg (fun y : D => (∏ i, x i (p i)) • y) (h p)

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

section CoefficientHost

local instance segmentFiniteForCoeff (i j : ℕ) : Finite (Segment i j) :=
  Finite.of_injective (fun p : Segment i j => (⟨p.val,p.property.2⟩ : Fin j))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

local instance segmentFintypeForCoeff (i j : ℕ) : Fintype (Segment i j) := Fintype.ofFinite _

variable {r : ℕ} {b k : Cardinal.{u}}

/-- Coefficients on ordered coordinate words freely determine the linear map from the actual
tensor product of the free abelian input groups. -/
def wordCoefficientLinear {I D : Type u} [AddCommGroup D] (T : (Segment 0 r → I) → D) :
    MagnusCoeff I (r:=r) →ₗ[ℤ] D :=
  freeIntegralWordFunctional T

theorem wordCoefficientLinear_on {I D : Type u} [AddCommGroup D] (T : (Segment 0 r → I) → D)
    (x : Segment 0 r → I) :
    wordCoefficientLinear T (PiTensorProduct.tprod ℤ (fun p => colorBasis (x p))) = T x :=
  freeIntegralWordFunctional_on T x

def guestDecodeLetter {I : Type u} (e : I ↪ Slot k) (s : Slot k) : I →₀ ℤ := by
  classical
  exact if h : s ∈ Set.range e then colorBasis h.choose else 0

theorem guestDecodeLetter_on {I : Type u} (e : I ↪ Slot k) (i : I) :
    guestDecodeLetter e (e i) = colorBasis i := by
  have h : e i ∈ Set.range e := ⟨i,rfl⟩
  rw [guestDecodeLetter,dite_eq_left h,e.injective h.choose_spec]

def guestCoefficientTable {I : Type u} (e : I ↪ Slot k)
    (F : MagnusCoeff I (r:=r) →+ SmallDivisible k) : Array r k (SmallDivisible k) :=
  fun x => F (PiTensorProduct.tprod ℤ (fun p => guestDecodeLetter e (x (finOfPhysical p))))

theorem guestCoefficientTable_on {I : Type u} (e : I ↪ Slot k)
    (F : MagnusCoeff I (r:=r) →+ SmallDivisible k) (x : Segment 0 r → I) :
    guestCoefficientTable e F (fun i => e (x (physicalOfFin i))) =
      F (PiTensorProduct.tprod ℤ (fun p => colorBasis (x p))) := by
  have hslot (p : Segment 0 r) : physicalOfFin (finOfPhysical p) = p :=
    Subtype.ext rfl
  simp only [guestCoefficientTable,hslot,guestDecodeLetter_on]

abbrev FreeHostLabel (r : ℕ) (b : Cardinal.{u}) := (Fin r → Slot b) × Slot b

def tagHostGenerators {I : Type u} (e : I ↪ Slot k) (f : Fin r → Slot k → Slot b)
    (tag : Slot k ↪ Slot b) : I ↪ FreeHostLabel r b :=
  ⟨fun x => (fun i => f i (e x),tag (e x)),
    fun _ _ he => e.injective (tag.injective (congrArg Prod.snd he))⟩

def magnusHostCoefficient (H : Array r b (SmallDivisible b)) :
    MagnusCoeff (FreeHostLabel r b) (r:=r) →ₗ[ℤ] SmallDivisible b :=
  wordCoefficientLinear (fun v : Segment 0 r → FreeHostLabel r b =>
    H (fun i => (v (physicalOfFin i)).1 i))

def carryCoefficient (tag : Slot k ↪ Slot b) : SmallDivisible k →ₗ[ℤ] SmallDivisible b :=
  Finsupp.lmapDomain (ULift.{u} RationalDivisibleAtom) ℤ tag

theorem carryCoefficient_eq (tag : Slot k ↪ Slot b) (x : SmallDivisible k) :
    carryCoefficient tag x = Finsupp.embDomain tag x := (Finsupp.embDomain_eq_mapDomain _ _).symm

theorem carryCoefficient_injective (tag : Slot k ↪ Slot b) :
    Function.Injective (carryCoefficient tag) := by
  intro x y h
  apply Finsupp.embDomain_injective tag
  simpa only [carryCoefficient_eq] using h

/-- Use the actual integer actions of the tensor and coefficient carriers.
The pointwise function is the original additive homomorphism. -/
private def guestCoefficientLinear {I : Type u}
    (F : MagnusCoeff I (r := r) →+ SmallDivisible k) :
    MagnusCoeff I (r := r) →ₗ[ℤ] SmallDivisible k where
  toFun := F
  map_add' := map_add F
  map_smul' c x := by
    let M : Module ℤ (MagnusCoeff I (r := r)) := inferInstance
    let D : Module ℤ (SmallDivisible k) := inferInstance
    change F (M.smul c x) = D.smul c (F x)
    exact (congrArg F (int_smul_eq_zsmul M c x)).trans
      ((map_zsmul F c x).trans (int_smul_eq_zsmul D c (F x)).symm)

/-- The fixed host functional matches the arbitrary guest functional on all Magnus coefficient
words after the tagged generator substitution. Ordinary linearity extends the real basis
agreement, preserving the same common output injection. -/
theorem magnusHostCoefficient_match {I : Type u} (e : I ↪ Slot k)
    (F : MagnusCoeff I (r:=r) →+ SmallDivisible k) (H : Array r b (SmallDivisible b))
    (f : Fin r → Slot k → Slot b) (tag : Slot k ↪ Slot b)
    (h : ∀ x, H (fun i => f i (x i)) = Finsupp.embDomain tag (guestCoefficientTable e F x)) :
    (magnusHostCoefficient H).comp (magnusLinearWord (r:=r) (tagHostGenerators e f tag)) =
      (carryCoefficient tag).comp (guestCoefficientLinear F) := by
  classical
  apply freeIntegralWords_ext
  intro v
  change magnusHostCoefficient H (magnusLinearWord (r:=r) (tagHostGenerators e f tag)
      (PiTensorProduct.tprod ℤ (fun p => colorBasis (v p)))) =
    carryCoefficient tag (F (PiTensorProduct.tprod ℤ (fun p => colorBasis (v p))))
  rw [magnusLinearWord,intervalMap_tprod]
  simp only [magnusLinearLetter_on]
  unfold magnusHostCoefficient
  rw [wordCoefficientLinear_on,carryCoefficient_eq]
  have he := h (fun i => e (v (physicalOfFin i)))
  rw [guestCoefficientTable_on] at he
  exact he

end CoefficientHost

end InvariantsUniversality.LastLayer1581
end
end

section
open scoped TensorProduct Cardinal
noncomputable section
namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

section RealFreeHost

variable {r : ℕ} {b : Cardinal.{u}} (hr : 0 < r) (H : Array r b (SmallDivisible b))

def hostLayerCharacter : lastLayer (FreeHostLabel r b) r →* Multiplicative (SmallDivisible b) :=
  (((magnusHostCoefficient H).toAddMonoidHom).comp
    (actualMagnusLast (FreeHostLabel r b) hr)).toMultiplicative

def actualFreeHostKernel : Subgroup (FreeNil (FreeHostLabel r b) r) :=
  (hostLayerCharacter hr H).ker.map (lastLayer (FreeHostLabel r b) r).subtype

theorem actualFreeHostKernel_le :
    actualFreeHostKernel hr H ≤ lastLayer (FreeHostLabel r b) r := by
  rintro x ⟨y,_,rfl⟩
  exact y.property

instance actualFreeHostKernelNormal : (actualFreeHostKernel hr H).Normal :=
  normal_of_le_lastLayer hr (actualFreeHostKernel_le hr H)

theorem mem_actualFreeHostKernel (x : lastLayer (FreeHostLabel r b) r) :
    x.val ∈ actualFreeHostKernel hr H ↔
      magnusHostCoefficient H (actualMagnusLast (FreeHostLabel r b) hr (Additive.ofMul x)) = 0 := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hxy : y = x := Subtype.ext he
    subst y
    exact (MonoidHom.mem_ker.mp hy)
  · intro he
    exact ⟨x,MonoidHom.mem_ker.mpr he,rfl⟩

abbrev actualFreeHostGroup :=
  FreeNil (FreeHostLabel r b) r ⧸ actualFreeHostKernel hr H

end RealFreeHost

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

section RealFreeGuestTransport

variable {r : ℕ} {a b : Cardinal.{u}} (hr : 0 < r)
variable {I : Type u} (N : Subgroup (FreeNil I r)) [N.Normal] (hN : N ≤ lastLayer I r)
variable (label : I ↪ Slot a)
variable (F : MagnusCoeff I (r:=r) →+ SmallDivisible a)
variable (hF : ∀ x : Additive (lastLayer I r), F (actualMagnusLast I hr x) = 0 ↔
  (Additive.toMul x).val ∈ N)
variable (H : Array r b (SmallDivisible b))
variable (l : Fin r → Slot a → Slot b) (out : Slot a ↪ Slot b)
variable (hTable : ∀ x, H (fun i => l i (x i)) = Finsupp.embDomain out (guestCoefficientTable label F x))

include hN F hF hTable in
omit [N.Normal] in
theorem hostFreeKernel_pullback :
    (actualFreeHostKernel hr H).comap (nilInclude r (tagHostGenerators label l out)) = N := by
  apply nilInclude_central_kernel_pullback r (tagHostGenerators label l out) hN (actualFreeHostKernel_le hr H)
  intro x hx
  let x' : lastLayer I r := ⟨x,hx⟩
  let e := tagHostGenerators label l out
  let y' := lowRestrict (nilMap r (FreeGroup.map e)) (r-1) x'
  change x ∈ N ↔ y'.val ∈ actualFreeHostKernel hr H
  rw [mem_actualFreeHostKernel hr H]
  change x ∈ N ↔
    magnusHostCoefficient H (actualMagnusLast (FreeHostLabel r b) hr
      ((lowRestrict (nilMap r (FreeGroup.map e)) (r-1)).toAdditive (Additive.ofMul x'))) = 0
  rw [actualMagnusLast_natural hr e (Additive.ofMul x')]
  have hmatch := DFunLike.congr_fun
    (magnusHostCoefficient_match label F H l out hTable) (actualMagnusLast I hr (Additive.ofMul x'))
  change magnusHostCoefficient H (magnusLinearWord e (actualMagnusLast I hr (Additive.ofMul x'))) =
    carryCoefficient out (F (actualMagnusLast I hr (Additive.ofMul x'))) at hmatch
  rw [hmatch]
  let c : SmallDivisible a := F (actualMagnusLast I hr (Additive.ofMul x'))
  have hcarry : carryCoefficient out c = 0 ↔ c = 0 :=
    (injective_iff_map_eq_zero' (carryCoefficient out)).mp (carryCoefficient_injective out) c
  exact (hF (Additive.ofMul x')).symm.trans hcarry.symm

include hN label F hF l out hTable in
theorem actualFreeQuotient_embeds_host :
    ∃ e : (FreeNil I r ⧸ N) →* actualFreeHostGroup hr H, Function.Injective e := by
  let f := nilInclude r (tagHostGenerators label l out)
  have h := hostFreeKernel_pullback hr N hN label F hF H l out hTable
  exact ⟨QuotientGroup.map N (actualFreeHostKernel hr H) f h.symm.le,
    exact_pullback_quotients_inject f N (actualFreeHostKernel hr H) h⟩

end RealFreeGuestTransport

end InvariantsUniversality.LastLayer1581
end
end

section
open scoped Cardinal BigOperators Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev DivisibleLetter := ULift.{u} RationalDivisibleAtom

def coefficientAddress {a : Cardinal.{u}} (x : SmallDivisible a)
    (i : Fin (Fintype.card x.support)) : x.support :=
  (Fintype.equivFin x.support).symm i

def coefficientStream {a : Cardinal.{u}} (x : SmallDivisible a) (k : ℕ × Bool) :
    Slot a ⊕ DivisibleLetter.{u} :=
  if hk : k.1 < Fintype.card x.support then
    let j := coefficientAddress x ⟨k.1,hk⟩
    if k.2 then Sum.inr (x j.val) else Sum.inl j.val
  else Sum.inr 0

def decodeCoefficientN {b : Cardinal.{u}} (marker : DivisibleLetter.{u} → Slot b)
    (p : ℕ × Bool → Slot b) (n : ℕ) : SmallDivisible b :=
  if ∀ j : Fin n, p (j.val,true) ∈ Set.range marker ∧ p (j.val,false) ∉ Set.range marker then
    ∑ j : Fin n, Finsupp.single (p (j.val,false)) (Function.invFun marker (p (j.val,true)))
  else 0

def decodeCoefficientStream {b : Cardinal.{u}} (marker : DivisibleLetter.{u} → Slot b)
    (p : ℕ × Bool → Slot b) : SmallDivisible b :=
  if hs : ∃ n, p (n,true) = marker 0 then decodeCoefficientN marker p (Nat.find hs) else 0

theorem coefficientStream_atom {a : Cardinal.{u}} (x : SmallDivisible a) (k : ℕ)
    (hk : k < Fintype.card x.support) :
    coefficientStream x (k,true) = Sum.inr (x (coefficientAddress x ⟨k,hk⟩).val) := by
  rw [coefficientStream,dite_eq_left hk]
  rfl

theorem coefficientStream_idx {a : Cardinal.{u}} (x : SmallDivisible a) (k : ℕ)
    (hk : k < Fintype.card x.support) :
    coefficientStream x (k,false) = Sum.inl (coefficientAddress x ⟨k,hk⟩).val := by
  rw [coefficientStream,dite_eq_left hk]
  rfl

theorem coefficientStream_stop {a : Cardinal.{u}} (x : SmallDivisible a) :
    coefficientStream x (Fintype.card x.support,true) = Sum.inr 0 := by simp [coefficientStream]

theorem decode_coefficientStream_correct {a b : Cardinal.{u}} (x : SmallDivisible a)
    (e : Slot a ⊕ DivisibleLetter.{u} ↪ Slot b) {p : ℕ × Bool → Slot b}
    (h : ∀ k, p k = e (coefficientStream x k)) :
    decodeCoefficientStream (fun c => e (Sum.inr c)) p =
      Finsupp.embDomain ((⟨Sum.inl,Sum.inl_injective⟩ : Slot a ↪ Slot a ⊕ DivisibleLetter.{u}).trans e) x := by
  let marker (c : DivisibleLetter.{u}) := e (Sum.inr c)
  let index : Slot a ↪ Slot b := (⟨Sum.inl,Sum.inl_injective⟩ : Slot a ↪ Slot a ⊕ DivisibleLetter.{u}).trans e
  let N := Fintype.card x.support
  have hs : ∃ n, p (n,true) = marker 0 :=
    ⟨N,(h _).trans (congrArg e (coefficientStream_stop x))⟩
  have hn : Nat.find hs = N := by
    refine le_antisymm (Nat.find_min' hs ((h _).trans (congrArg e (coefficientStream_stop x)))) ?_
    apply Nat.le_of_not_lt
    intro hlt
    have hk := Nat.find_spec hs
    rw [h,coefficientStream_atom x _ hlt] at hk
    have hz := Sum.inr_injective (e.injective hk)
    exact Finsupp.mem_support_iff.mp (coefficientAddress x ⟨_,hlt⟩).property hz
  change decodeCoefficientStream marker p = Finsupp.embDomain index x
  unfold decodeCoefficientStream
  rw [dite_eq_left hs,hn]
  have hAtom (j : Fin N) : p (j.val,true) = marker (x (coefficientAddress x j).val) :=
    (h _).trans (congrArg e (coefficientStream_atom x _ j.isLt))
  have hAddr (j : Fin N) : p (j.val,false) = index (coefficientAddress x j).val :=
    (h _).trans (congrArg e (coefficientStream_idx x _ j.isLt))
  have hValid : ∀ j : Fin N, p (j.val,true) ∈ Set.range marker ∧ p (j.val,false) ∉ Set.range marker := by
    intro j
    refine ⟨⟨_,(hAtom j).symm⟩,?_⟩
    rintro ⟨c,hc⟩
    rw [hAddr] at hc
    exact Sum.inr_ne_inl (e.injective hc)
  have hInject : Function.Injective marker := fun _ _ h => Sum.inr_injective (e.injective h)
  unfold decodeCoefficientN
  rw [ite_eq_left hValid]
  have hsum : (∑ j : Fin N, Finsupp.single (p (j.val,false)) (Function.invFun marker (p (j.val,true)))) =
      ∑ j : Fin N, Finsupp.single (index (coefficientAddress x j).val) (x (coefficientAddress x j).val) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hAddr,hAtom,Function.leftInverse_invFun hInject]
  rw [hsum]
  let part (j : x.support) := Finsupp.single (index j.val) (x j.val)
  have he := ((Fintype.equivFin x.support).symm).sum_comp part
  change (∑ j : Fin N, part ((Fintype.equivFin x.support).symm j)) = _
  rw [he,Finset.univ_eq_attach]
  have hattach := Finset.sum_attach x.support (fun j => Finsupp.single (index j) (x j))
  change (∑ j ∈ x.support.attach, Finsupp.single (index j.val) (x j.val)) = _
  rw [hattach]
  have hf : (Finsupp.embDomain.addMonoidHom index) x =
      ∑ j ∈ x.support, Finsupp.single (index j) (x j) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    change (Finsupp.embDomain.addMonoidHom index) (∑ j ∈ x.support, Finsupp.single j (x j)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Finsupp.embDomain_single index j (x j)
  exact hf.symm
end
end IU.Root.Ch17.JointGroups
end

section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev Digit := ℕ × Bool
abbrev TableWordTag := ULift.{u} (ℕ × Digit)

instance tableWordTag_Countable : Countable (TableWordTag.{u}) :=
  Countable.of_equiv (ℕ × Digit) Equiv.ulift.symm

instance divisibleLetter_Countable : Countable (DivisibleLetter.{u}) :=
  let _ := rationalDivisibleAtom_countable
  Countable.of_equiv RationalDivisibleAtom Equiv.ulift.symm

def coefficientAlphabetSlot {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) :
    (Slot a ⊕ DivisibleLetter.{u}) ↪ Slot a :=
  toOrdinalSlots (by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
    have hD : Cardinal.mk DivisibleLetter.{u} ≤ a := Cardinal.mk_le_aleph0.trans ha
    exact (add_le_add_right hD a).trans_eq (Cardinal.add_eq_self ha))

def coefficientTaggedSlot {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) :
    (Slot a × TableWordTag.{u}) ↪ Slot a :=
  toOrdinalSlots (slot_card_pair ha (Cardinal.mk_ord_toType a).le (Cardinal.mk_le_aleph0.trans ha))

abbrev CoeffProfile (b : Cardinal.{u}) :=
  (ULift.{u} Digit → Slot b) × (DivisibleLetter.{u} → Slot b)

theorem countable_function_slot_bound {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b)
    (I : Type u) [Countable I] : Cardinal.mk (I → Slot b) ≤ b := by
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hb).ne' Cardinal.mk_le_aleph0).trans_eq hpow

def coefficientProfileSlot {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b) :
    CoeffProfile b ↪ Slot b :=
  letI : Countable (ULift.{u} Digit) := Countable.of_equiv Digit Equiv.ulift.symm
  toOrdinalSlots (slot_card_pair hb
    (countable_function_slot_bound hb hpow _) (countable_function_slot_bound hb hpow _))

def coefficientPaintRequest {r : ℕ} {a : Cardinal.{u}} (head : Fin r) (ha : ℵ₀ ≤ a)
    (T : ℕ → Array r a (SmallDivisible a)) : Array r a (Slot a) :=
  letI : Nonempty (Slot a × TableWordTag.{u}) := ⟨(zeroSlot ha,⟨(0,0,false)⟩)⟩
  let d := Function.invFun (coefficientTaggedSlot ha)
  fun x => coefficientAlphabetSlot ha
    (coefficientStream (T (d (x head)).2.down.1 (fun i => (d (x i)).1)) (d (x head)).2.down.2)

theorem coefficientPaintRequest_on {r : ℕ} {a : Cardinal.{u}} (head : Fin r) (ha : ℵ₀ ≤ a)
    (T : ℕ → Array r a (SmallDivisible a)) (n : ℕ) (x : Fin r → Slot a) (k : Digit) :
    coefficientPaintRequest head ha T (fun i => coefficientTaggedSlot ha (x i,⟨(n,k)⟩)) =
      coefficientAlphabetSlot ha (coefficientStream (T n x) k) := by
  let : Nonempty (Slot a × TableWordTag.{u}) := ⟨(zeroSlot ha,⟨(0,0,false)⟩)⟩
  let d := Function.invFun (coefficientTaggedSlot ha)
  have hd (i : Fin r) : d (coefficientTaggedSlot ha (x i,⟨(n,k)⟩)) = (x i,⟨(n,k)⟩) :=
    Function.leftInverse_invFun (coefficientTaggedSlot ha).injective _
  change coefficientAlphabetSlot ha (coefficientStream
    (T (d (coefficientTaggedSlot ha (x head,⟨(n,k)⟩))).2.down.1
      (fun i => (d (coefficientTaggedSlot ha (x i,⟨(n,k)⟩))).1))
    (d (coefficientTaggedSlot ha (x head,⟨(n,k)⟩))).2.down.2) = _
  simp only [hd]

def coefficientReadHost {r : ℕ} {b : Cardinal.{u}} (head : Fin r) (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b)
    (H : Array r b (Slot b)) : Array r b (SmallDivisible b) :=
  letI : Nonempty (CoeffProfile b) := ⟨(fun _ => zeroSlot hb,fun _ => zeroSlot hb)⟩
  let d := Function.invFun (coefficientProfileSlot hb hpow)
  fun x => decodeCoefficientStream (d (x head)).2 (fun k => H (fun i => (d (x i)).1 ⟨k⟩))

theorem coefficientReadHost_on {r : ℕ} {b : Cardinal.{u}} (head : Fin r) (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b)
    (H : Array r b (Slot b)) (f : Fin r → CoeffProfile b) :
    coefficientReadHost head hb hpow H (fun i => coefficientProfileSlot hb hpow (f i)) =
      decodeCoefficientStream (f head).2 (fun k => H (fun i => (f i).1 ⟨k⟩)) := by
  let : Nonempty (CoeffProfile b) := ⟨(fun _ => zeroSlot hb,fun _ => zeroSlot hb)⟩
  let d := Function.invFun (coefficientProfileSlot hb hpow)
  have hd (i : Fin r) : d (coefficientProfileSlot hb hpow (f i)) = f i :=
    Function.leftInverse_invFun (coefficientProfileSlot hb hpow).injective _
  change decodeCoefficientStream (d (coefficientProfileSlot hb hpow (f head))).2
    (fun k => H (fun i => (d (coefficientProfileSlot hb hpow (f i))).1 ⟨k⟩)) = _
  simp only [hd]

theorem coefficient_one_array_recovers {r : ℕ} {a b : Cardinal.{u}} (head : Fin r)
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b) (T : ℕ → Array r a (SmallDivisible a))
    (H : Array r b (Slot b)) (h : WeakArrayReceives (coefficientPaintRequest head ha T) H) :
    ∃ (e : Slot a ↪ Slot b) (f : ℕ → Fin r → Slot a → Slot b),
      ∀ n x, coefficientReadHost head (ha.trans hab) hpow H (fun i => f n i (x i)) =
        Finsupp.embDomain e (T n x) := by
  obtain ⟨l,e,hl⟩ := h
  let E := (coefficientAlphabetSlot ha).trans e
  let eBasis : Slot a ↪ Slot b := (⟨Sum.inl,Sum.inl_injective⟩ : Slot a ↪ Slot a ⊕ DivisibleLetter.{u}).trans E
  let F (n : ℕ) (i : Fin r) (x : Slot a) : CoeffProfile b :=
    (fun k => l i (coefficientTaggedSlot ha (x,⟨(n,k.down)⟩)),fun c => E (Sum.inr c))
  refine ⟨eBasis,fun n i x => coefficientProfileSlot (ha.trans hab) hpow (F n i x),fun n x => ?_⟩
  rw [coefficientReadHost_on]
  apply decode_coefficientStream_correct (T n x) E
  intro k
  have hA := hl (fun i => coefficientTaggedSlot ha (x i,⟨(n,k)⟩))
  rw [coefficientPaintRequest_on] at hA
  exact hA

/-- Reading coefficients (15.3.5, uni:read). Apply a given weak
receiving family unchanged in its index set. An entire countable list
gets the same basis-index injection, with labels chosen per member. -/
theorem reading_coefficients_exact {r : ℕ} (hr : 2 ≤ r) {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (S : Set (Array r b (Slot b)))
    (hS : ∀ A : Array r a (Slot a), ∃ H ∈ S, WeakArrayReceives A H) :
    ∃ decode : S → Array r b (SmallDivisible b),
      ∀ T : ℕ → Array r a (SmallDivisible a),
      ∃ (H : S) (e : Slot a ↪ Slot b) (f : ℕ → Fin r → Slot a → Slot b),
        ∀ n x, decode H (fun i => f n i (x i)) = Finsupp.embDomain e (T n x) := by
  let head : Fin r := ⟨0,by omega⟩
  refine ⟨fun H => coefficientReadHost head (ha.trans hab) hpow H.val,fun T => ?_⟩
  obtain ⟨H,hH,h⟩ := hS (coefficientPaintRequest head ha T)
  obtain ⟨e,f,hf⟩ := coefficient_one_array_recovers head ha hab hpow T H h
  exact ⟨⟨H,hH⟩,e,f,hf⟩

end
end IU.Root.Ch17.JointGroups
end

section
open scoped TensorProduct Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

section QuotientGeneratorBound

theorem lower_commutative_zero {G : Type u} [CommGroup G] {d : ℕ} (hd : 0 < d) :
    lower G d = ⊥ := by
  have h₁ : lower G 1 = ⊥ := by
    change commutator G = ⊥
    exact commutator_eq_bot G
  exact le_antisymm
    ((lower_antitone G hd).trans h₁.le) bot_le

def freeAbelianLetters (I : Type u) (r : ℕ) (hr : 0 < r) :
    FreeNil I r →* Multiplicative (I →₀ ℤ) :=
  nilLift (fun i => Multiplicative.ofAdd (colorBasis i)) (lower_commutative_zero hr)

theorem freeAbelianLetters_kills_last (I : Type u) {r : ℕ} (hr2 : 2 ≤ r)
    (x : FreeNil I r) (hx : x ∈ lastLayer I r) :
    freeAbelianLetters I r (by omega) x = 1 := by
  have H := lower_map_le (freeAbelianLetters I r (by omega)) (r-1)
    (Subgroup.mem_map_of_mem (freeAbelianLetters I r (by omega)) hx)
  rw [lower_commutative_zero (by omega : 0 < r-1)] at H
  exact Subgroup.mem_bot.mp H

/-- The guest generator bound follows from the actual quotient size, not a new hypothesis
on the choice of free presentation. Last-layer relations at r≥2 never identify distinct
marked generators in the free integral abelianization. -/
theorem mk_free_labels_le_quotient {I : Type u} {r : ℕ} (hr2 : 2 ≤ r)
    (N : Subgroup (FreeNil I r)) [N.Normal] (hN : N ≤ lastLayer I r) :
    Cardinal.mk I ≤ Cardinal.mk (FreeNil I r ⧸ N) := by
  let f := freeAbelianLetters I r (by omega)
  let g := QuotientGroup.lift N f (fun _ hx => freeAbelianLetters_kills_last I hr2 _ (hN hx))
  apply Cardinal.mk_le_of_injective (f := fun i => QuotientGroup.mk' N (nilProj I r (FreeGroup.of i)))
  intro i j h
  have h' := congrArg g h
  change f (nilProj I r (FreeGroup.of i)) = f (nilProj I r (FreeGroup.of j)) at h'
  simp only [f,freeAbelianLetters,nilLift_gen] at h'
  exact colorBasis_injective (Multiplicative.ofAdd.injective h')

end QuotientGeneratorBound
end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

/-- A weak family determines one coefficient decoder before any guest is chosen.
For each actual last-layer quotient, construct its coefficient map and pick the
same tagged quotient embedding, rather than assuming the two kernel-read hypotheses. -/
theorem actualFreeWeakFamily_embeds_every_quotient {r : ℕ} (hr2 : 2 ≤ r)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (S : Set (Array r b (Slot b)))
    (hS : ∀ A : Array r a (Slot a), ∃ H ∈ S, WeakArrayReceives A H) :
    let hr : 0 < r := by omega
    ∃ decode : S → Array r b (SmallDivisible b),
      ∀ (I : Type u) (N : Subgroup (FreeNil I r)) (hNormal : N.Normal),
        letI := hNormal
        N ≤ lastLayer I r → Cardinal.mk (FreeNil I r ⧸ N) ≤ a →
        ∃ (J : S) (e : (FreeNil I r ⧸ N) →* actualFreeHostGroup hr (decode J)),
          Function.Injective e := by
  let hr : 0 < r := by omega
  obtain ⟨decode,reads⟩ := reading_coefficients_exact hr2 ha hab hpow S hS
  refine ⟨decode,?_⟩
  intro I N hNormal
  let _ : N.Normal := hNormal
  change N ≤ lastLayer I r → Cardinal.mk (FreeNil I r ⧸ N) ≤ a →
    ∃ (J : S) (e : (FreeNil I r ⧸ N) →* actualFreeHostGroup hr (decode J)),
      Function.Injective e
  intro hN hQ
  let label : I ↪ Slot a := toOrdinalSlots ((mk_free_labels_le_quotient hr2 N hN).trans hQ)
  obtain ⟨F,hF⟩ := actualFreeGuest_coefficient_kernel_original_magnus I hr N hQ
  obtain ⟨J,tag,l,hl⟩ := reads (fun _ : ℕ => guestCoefficientTable label F)
  obtain ⟨e,he⟩ := actualFreeQuotient_embeds_host hr N hN label F hF (decode J) (l 0) tag (hl 0)
  exact ⟨J,e,he⟩

end InvariantsUniversality.LastLayer1581
end
end

section
open scoped Cardinal BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

theorem mk_freeGroup_le {I : Type u} {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hI : Cardinal.mk I ≤ k) : Cardinal.mk (FreeGroup I) ≤ k := by
  have h : Cardinal.mk (I × Bool) ≤ k := by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_bool,Cardinal.lift_ofNat]
    exact Cardinal.mul_le_of_le hk hI ((Cardinal.ofNat_le_aleph0 (n:=2)).trans hk)
  have hS : Function.Surjective (FreeGroup.mk (α:=I)) :=
    Quot.mk_surjective
  exact (Cardinal.mk_le_of_surjective hS).trans
    ((Cardinal.mk_list_le_max _).trans (max_le hk h))

theorem mk_freeNil_quotient_le {I : Type u} {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hI : Cardinal.mk I ≤ k) (r : ℕ) (N : Subgroup (FreeNil I r)) [N.Normal] :
    Cardinal.mk (FreeNil I r ⧸ N) ≤ k :=
  (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective N)).trans
    ((Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective (lower (FreeGroup I) r))).trans
      (mk_freeGroup_le hk hI))

end InvariantsUniversality.LastLayer1581
end
end

section
open scoped TensorProduct Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

variable {b : Cardinal.{u}}

theorem mk_freeHostLabel_le (r : ℕ) (hb : ℵ₀ ≤ b) :
    Cardinal.mk (FreeHostLabel r b) ≤ b := by
  have h := mk_finite_dependent_product_le (fun _ : Fin r => Slot b) hb
    (fun _ => (Cardinal.mk_ord_toType b).le)
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact Cardinal.mul_le_of_le hb h le_rfl

end InvariantsUniversality.LastLayer1581
end
end

section
open scoped TensorProduct Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

section RealFreeHost

variable {r : ℕ} {b : Cardinal.{u}} (hr : 0 < r) (H : Array r b (SmallDivisible b))

theorem mk_actualFreeHostGroup_le (hb : ℵ₀ ≤ b) :
    Cardinal.mk (actualFreeHostGroup hr H) ≤ b :=
  mk_freeNil_quotient_le hb (mk_freeHostLabel_le r hb) r (actualFreeHostKernel hr H)

def actualFreeHostCode (hb : ℵ₀ ≤ b) (exactClass : Bool)
    (he : exactClass = true → lower (actualFreeHostGroup hr H) (r-1) ≠ ⊥) :
    FreeClassCode r exactClass b :=
  ⟨normalGroup (actualFreeHostGroup hr H) (mk_actualFreeHostGroup_le hr H hb),by
    refine ⟨FreeHostLabel r b,actualFreeHostKernel hr H,actualFreeHostKernel_le hr H,
      actualFreeHostKernelNormal hr H,⟨normalGroupIso (mk_actualFreeHostGroup_le hr H hb)⟩,he⟩⟩

end RealFreeHost

/-- An embedding detects nonvanishing of the actual lower-central series in any degree.
It permits the same host family to be filtered for exact class without changing the bound. -/
theorem lower_ne_bot_of_injective {G H : Type u} [Group G] [Group H]
    (e : G →* H) (he : Function.Injective e) (d : ℕ) (hG : lower G d ≠ ⊥) :
    lower H d ≠ ⊥ := by
  intro hH
  apply hG
  apply le_antisymm ?_ bot_le
  intro x hx
  have hm := lower_map_le e d (Subgroup.mem_map_of_mem e hx)
  rw [hH] at hm
  exact Subgroup.mem_bot.mpr (he ((Subgroup.mem_bot.mp hm).trans (map_one e).symm))

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

/-- The actual marked free quotient embeds into a host chosen from one fixed family.
The exact Magnus coefficient kernel and simultaneous reader are the actual proved inputs. -/
theorem weakCover_gives_actualFreeInternal {r : ℕ} (hr2 : 2 ≤ r)
    {a b q : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (exactClass : Bool) (h : WeakArrayCover r a b q) :
    actualFreeInternalCover r exactClass a b q := by
  let hr : 0 < r := by omega
  have hb := ha.trans hab
  obtain ⟨S,hS,hCover⟩ := h
  obtain ⟨decode,embeds⟩ := actualFreeWeakFamily_embeds_every_quotient hr2 ha hab hpow S hCover
  let good : Set S := {X | exactClass = true →
    lower (actualFreeHostGroup hr (decode X)) (r-1) ≠ ⊥}
  let code : good → FreeClassCode r exactClass b :=
    fun H => actualFreeHostCode hr (decode H.val) hb exactClass H.property
  refine ⟨Set.range code,(Cardinal.mk_range_le (f:=code)).trans
    ((Cardinal.mk_subtype_le _).trans hS),?_⟩
  intro G
  let _ := G.val.group
  obtain ⟨I,N,hN,hNormal,⟨eG⟩,hExact⟩ := G.property
  let _ := hNormal
  have hQ : Cardinal.mk (FreeNil I r ⧸ N) ≤ a :=
    (Cardinal.mk_congr eG.toEquiv).trans_le
      ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a))
  obtain ⟨J,e,he⟩ := embeds I N hNormal hN hQ
  have hg : J ∈ good := fun H =>
    lower_ne_bot_of_injective e he (r-1) (hExact H)
  let z : good := ⟨J,hg⟩
  refine ⟨code z,⟨z,rfl⟩,?_⟩
  let hHost := mk_actualFreeHostGroup_le hr (decode J) hb
  let _ : Group (normalGroup (actualFreeHostGroup hr (decode J)) hHost).verts :=
    (normalGroup _ hHost).group
  exact ⟨(normalGroupIso hHost).toMonoidHom.comp (e.comp eG.symm.toMonoidHom),
    (normalGroupIso hHost).injective.comp (he.comp eG.symm.injective)⟩

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct commutatorElement InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

section ActualFreeWord

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {C : Type v} [AddCommGroup C] {r : ℕ} (hr : 0 < r)
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

/-- The literal guest free group is used here; one such generator for every value in every
labeled axis. Other free words are not identified before taking the actual last layer. -/
def actualFreeReader :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
    FreeNil (FreeMark X (r:=r)) r →* OnePlus (Contracted (C:=C) X hr) := by
  letI : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  exact nilLift (actualFreeMarks X hr a) (actualPathGroup_class_at_most X hr (terminalContract X r a))

end ActualFreeWord

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct commutatorElement InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

section ActualFreeWord

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {C : Type v} [AddCommGroup C] {r : ℕ} (hr : 0 < r)
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

def freeTableGenerators (f : ∀ p : Segment 0 r, X p.val) (n : ℕ) :
    FreeNil (FreeMark X (r:=r)) r :=
  if hn : n < r then
    let q : Segment 0 r := ⟨n,Nat.zero_le _,hn⟩
    nilProj _ r (FreeGroup.of ⟨q,f q⟩)
  else 1

theorem actualFreeReader_gen (f : ∀ p : Segment 0 r, X p.val) (n : ℕ) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
    actualFreeReader X hr a (freeTableGenerators X f n) =
      squarePathUnit (actualEdges X hr a f n)
        (adjacentOnly_square (actualEdges_adjacent X hr a f) n) := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  by_cases hn : n < r
  · let q : Segment 0 r := ⟨n,Nat.zero_le _,hn⟩
    simp only [freeTableGenerators,dite_eq_left hn,actualFreeReader,nilLift_gen]
    exact actualFreeMark_reads_axis X hr a f q
  · simp only [freeTableGenerators,dite_eq_right hn,map_one]
    exact (actualEdgeUnit_eq_one_of_outside X hr a f n hn).symm

theorem actualFreeReader_word (f : ∀ p : Segment 0 r, X p.val) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
    coordinate (actualFreeReader X hr a (leftWord (freeTableGenerators X f) (r-1))) = (0,a f) := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  rw [leftWord_map]
  simp_rw [actualFreeReader_gen]
  exact actualTensorEdgeWord_coordinate X hr a f

end ActualFreeWord

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct commutatorElement InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

section ActualFreeWord

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {C : Type v} [AddCommGroup C] {r : ℕ} (hr : 0 < r)
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

/-- Only the reader kernel in the honest last layer is used as the quotient subgroup. In
particular this lower-bound construction does not use a Magnus–Witt injectivity assumption. -/
def freeTableKernel : Subgroup (FreeNil (FreeMark X (r:=r)) r) :=
  letI : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  (actualFreeReader X hr a).ker ⊓ lastLayer (FreeMark X (r:=r)) r

theorem freeTableKernel_le_last :
    freeTableKernel X hr a ≤ lastLayer (FreeMark X (r:=r)) r := inf_le_right

instance freeTableKernelNormal : (freeTableKernel X hr a).Normal :=
  normal_of_le_lastLayer hr (freeTableKernel_le_last X hr a)

/-- The actual quotient kills exactly last-layer elements killed by the signed
physical reader. This is a statement about every genuine free nilpotent element. -/
theorem actualFreeQuotientKernel_coordinate_iff (x : FreeNil (FreeMark X (r:=r)) r) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) :=
      contractedRing X hr (terminalContract X r a)
    QuotientGroup.mk' (freeTableKernel X hr a) x = 1 ↔
      coordinate (actualFreeReader X hr a x) = 0 ∧ x ∈ lastLayer (FreeMark X (r:=r)) r := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  have hg : QuotientGroup.mk' (freeTableKernel X hr a) x = 1 ↔ x ∈ freeTableKernel X hr a :=
    QuotientGroup.eq_one_iff x
  refine hg.trans ?_
  change (actualFreeReader X hr a x = 1 ∧ x ∈ lastLayer (FreeMark X (r:=r)) r) ↔ _
  exact ⟨fun h => ⟨(coordinate_eq_zero_iff _).2 h.1,h.2⟩,
    fun h => ⟨(coordinate_eq_zero_iff _).1 h.1,h.2⟩⟩

end ActualFreeWord

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct commutatorElement InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

section ActualFreeWord

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {C : Type v} [AddCommGroup C] {r : ℕ} (hr : 0 < r)
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

def freeTableQuotientWord (f : ∀ p : Segment 0 r, X p.val) :
    FreeNil (FreeMark X (r:=r)) r ⧸ freeTableKernel X hr a :=
  QuotientGroup.mk' _ (leftWord (freeTableGenerators X f) (r-1))

/-- The quotient by a subgroup of the last layer reads the exact original tensor values in
every external ambient group. No nilpotence or commutator formula is required of that host. -/
theorem actualFreeQuotient_reads (f g : ∀ p : Segment 0 r, X p.val) :
    freeTableQuotientWord X hr a f = freeTableQuotientWord X hr a g ↔ a f = a g := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  let x := leftWord (freeTableGenerators X f) (r-1)
  let y := leftWord (freeTableGenerators X g) (r-1)
  have hx : x ∈ lastLayer (FreeMark X (r:=r)) r :=
    leftWord_lowerCentral (freeTableGenerators X f) (r-1)
  have hy : y ∈ lastLayer (FreeMark X (r:=r)) r :=
    leftWord_lowerCentral (freeTableGenerators X g) (r-1)
  change (x : FreeNil (FreeMark X (r:=r)) r ⧸ freeTableKernel X hr a) = y ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  change (actualFreeReader X hr a (x/y) = 1 ∧ x/y ∈ lastLayer (FreeMark X (r:=r)) r) ↔ _
  rw [map_div,div_eq_one]
  have hv (p : (p : Segment 0 r) → X p.val) :
      coordinate (actualFreeReader X hr a (leftWord (freeTableGenerators X p) (r-1))) = (0,a p) :=
    actualFreeReader_word X hr a p
  constructor
  · intro H
    have hEq := congrArg coordinate H.1
    change coordinate (actualFreeReader X hr a (leftWord (freeTableGenerators X f) (r-1))) =
      coordinate (actualFreeReader X hr a (leftWord (freeTableGenerators X g) (r-1))) at hEq
    rw [hv f,hv g] at hEq
    exact congrArg Prod.snd hEq
  · intro H
    refine ⟨coordinate_injective ?_,(lastLayer (FreeMark X (r:=r)) r).div_mem hx hy⟩
    change coordinate (actualFreeReader X hr a (leftWord (freeTableGenerators X f) (r-1))) =
      coordinate (actualFreeReader X hr a (leftWord (freeTableGenerators X g) (r-1)))
    rw [hv f,hv g,H]

theorem actualFreeQuotient_reads_in_arbitrary_host {H : Type w} [Group H]
    (emb : (FreeNil (FreeMark X (r:=r)) r ⧸ freeTableKernel X hr a) →* H)
    (he : Function.Injective emb) (f g : ∀ p : Segment 0 r, X p.val) :
    emb (freeTableQuotientWord X hr a f) = emb (freeTableQuotientWord X hr a g) ↔ a f = a g :=
  he.eq_iff.trans (actualFreeQuotient_reads X hr a f g)

end ActualFreeWord

end InvariantsUniversality.LastLayer1581
end
end

section
open scoped TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization
noncomputable section
namespace InvariantsUniversality.LastLayer1581

universe u v

section ProjectionSupport

variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)]
variable {r : ℕ} (hr : 0 < r) {C : Type v} [AddCommGroup C]
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

/-- The actual finite mark in the quotient is the projection of the
original generator, with identity outside the genuine slots. -/
theorem actualFreeFiniteMarkedEdge_eq_quotientGenerator
    (f : ∀ p : Segment 0 r, X p.val) (n : ℕ) :
    (if hn : n < r then
      let q := physicalOfFin (⟨n,hn⟩ : Fin r)
      QuotientGroup.mk' (freeTableKernel X hr a)
        (nilProj _ r (FreeGroup.of ⟨q,f q⟩))
    else 1) =
      QuotientGroup.mk' (freeTableKernel X hr a) (freeTableGenerators X f n) := by
  by_cases hn : n < r
  · simp only [dite_eq_left hn,physicalOfFin,freeTableGenerators]
  · simp only [dite_eq_right hn,freeTableGenerators,map_one]

/-- The true finite marked word is the projection of the original free word
by the same kernel, not a word in a replacement host. -/
theorem actualFreeFiniteMarkedWord_eq_quotientWord (f : ∀ p : Segment 0 r, X p.val) :
    leftWord (fun n => if hn : n < r then
      let q := physicalOfFin (⟨n,hn⟩ : Fin r)
      QuotientGroup.mk' (freeTableKernel X hr a)
        (nilProj _ r (FreeGroup.of ⟨q,f q⟩))
    else 1) (r-1) = freeTableQuotientWord X hr a f := by
  let e := QuotientGroup.mk' (freeTableKernel X hr a)
  have h :=
    congrArg (fun g : ℕ → (FreeNil (FreeMark X (r:=r)) r ⧸ freeTableKernel X hr a) =>
      leftWord g (r-1))
      (funext (actualFreeFiniteMarkedEdge_eq_quotientGenerator X hr a f))
  exact h.trans (leftWord_map e (freeTableGenerators X f) (r-1)).symm

end ProjectionSupport
end InvariantsUniversality.LastLayer1581
end
end

section
open scoped BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u w

section ConcreteTableGuests

variable {L O : Type u} {r : ℕ} (hr : 0 < r) (T : (Segment 0 r → L) → O)

abbrev FreeTableGroup :=
  FreeNil (FreeMark (axesFor L) (r:=r)) r ⧸ freeTableKernel (axesFor L) hr (integralColorTable T)

def freeTableBitWord (x : Segment 0 r → L) : FreeTableGroup hr T :=
  freeTableQuotientWord (axesFor L) hr (integralColorTable T) (fun i => colorBasis (x i))

theorem freeTableBitWord_reads_in_arbitrary_host {H : Type w} [Group H]
    (e : FreeTableGroup hr T →* H) (he : Function.Injective e) (x y : Segment 0 r → L) :
    e (freeTableBitWord hr T x) = e (freeTableBitWord hr T y) ↔ T x = T y := by
  change e (freeTableQuotientWord (axesFor L) hr (integralColorTable T) _) =
    e (freeTableQuotientWord (axesFor L) hr (integralColorTable T) _) ↔ _
  rw [actualFreeQuotient_reads_in_arbitrary_host (axesFor L) hr (integralColorTable T) e he,
    integralColorTable_reads,integralColorTable_reads,colorBasis_injective.eq_iff]

end ConcreteTableGuests
end InvariantsUniversality.LastLayer1581
end
end

section
open scoped TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

section Presentation

variable {L O : Type u} {r : ℕ} (hr : 0 < r) (T : (Fin r → L) → O)

def freeColorMark (p : Segment 0 r) (z : L ⊕ O) : FreeTableGroup hr (paddedTable hr T) :=
  QuotientGroup.mk' _ (nilProj _ r (FreeGroup.of ⟨p,colorBasis z⟩))

theorem freeColorWord (w : Segment 0 r → L ⊕ O) :
    orderedRead (fun i => freeColorMark hr T (physicalOfFin i) (w (physicalOfFin i))) =
      freeTableBitWord hr (paddedTable hr T) w := by
  exact actualFreeFiniteMarkedWord_eq_quotientWord (axesFor (L ⊕ O)) hr
    (integralColorTable (paddedTable hr T)) (fun i => colorBasis (w i))

def freeWordPresentation : ActualWordTable T (FreeTableGroup hr (paddedTable hr T)) where
  mark i z := freeColorMark hr T (physicalOfFin i) (.inl z)
  readColor := ⟨fun color => freeTableBitWord hr (paddedTable hr T) (fun _ => Sum.inr color),by
    intro c d h
    have e := (freeTableBitWord_reads_in_arbitrary_host hr (paddedTable hr T)
      (MonoidHom.id _) (fun _ _ h => h) (fun _ => Sum.inr c) (fun _ => Sum.inr d)).mp h
    exact (paddedTable_probe hr T c).symm.trans (e.trans (paddedTable_probe hr T d))⟩
  reads x := by
    let w : Segment 0 r → L ⊕ O := fun p => Sum.inl (x (finOfPhysical p))
    change orderedRead (fun i => freeColorMark hr T (physicalOfFin i) (w (physicalOfFin i))) =
      freeTableBitWord hr (paddedTable hr T) (fun _ => Sum.inr (T x))
    rw [freeColorWord hr T w]
    apply (freeTableBitWord_reads_in_arbitrary_host hr (paddedTable hr T)
      (MonoidHom.id _) (fun _ _ h => h) _ _).mpr
    exact (paddedTable_left hr T x).trans (paddedTable_probe hr T (T x)).symm

end Presentation
end InvariantsUniversality.LastLayer1581
end
end

section
open scoped Cardinal TensorProduct commutatorElement InvariantsUniversality.LastLayer1581.IntegralPathUnitization
noncomputable section
namespace InvariantsUniversality.LastLayer1581

universe u v

section ActualOneClass

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {C : Type v} [AddCommGroup C] {r : ℕ} (hr : 0 < r)
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)
/-- The literal marked commutator is an element of the real quotient's last layer. -/
theorem actualFreeQuotientWord_mem_lastLayer (f : ∀ p : Segment 0 r, X p.val) :
    freeTableQuotientWord X hr a f ∈
      lower (FreeNil (FreeMark X (r:=r)) r ⧸ freeTableKernel X hr a) (r-1) := by
  let e := QuotientGroup.mk' (freeTableKernel X hr a)
  exact lower_map_le e (r-1)
    (Subgroup.mem_map_of_mem e (leftWord_lowerCentral (freeTableGenerators X f) (r-1)))

/-- If the original table reads a nonzero value, this very quotient word is not the identity. -/
theorem actualFreeQuotientWord_ne_one_of_nonzero (f : ∀ p : Segment 0 r, X p.val)
    (hne : a f ≠ 0) : freeTableQuotientWord X hr a f ≠ 1 := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  let x := leftWord (freeTableGenerators X f) (r-1)
  intro h
  have hq : QuotientGroup.mk' (freeTableKernel X hr a) x = 1 := h
  have hz : coordinate (actualFreeReader X hr a x) = 0 :=
    ((actualFreeQuotientKernel_coordinate_iff X hr a x).mp hq).1
  have hc : coordinate (actualFreeReader X hr a x) = (0,a f) :=
    actualFreeReader_word X hr a f
  exact hne (congrArg Prod.snd (hc.symm.trans hz))

/-- One independent nonzero color already forces exact class, even for a constant table. -/
theorem actualFreeQuotient_nonzero_exact_class (f : ∀ p : Segment 0 r, X p.val) (hne : a f ≠ 0) :
    lower (FreeNil (FreeMark X (r:=r)) r ⧸ freeTableKernel X hr a) r = ⊥ ∧
      lower (FreeNil (FreeMark X (r:=r)) r ⧸ freeTableKernel X hr a) (r-1) ≠ ⊥ := by
  let Q := FreeNil (FreeMark X (r:=r)) r ⧸ freeTableKernel X hr a
  let e : FreeNil (FreeMark X (r:=r)) r →* Q := QuotientGroup.mk' _
  constructor
  · rw [← lower_map_eq_of_surjective e (QuotientGroup.mk'_surjective _) r,freeNil_lower_eq_bot]
    exact Subgroup.map_bot _
  · intro hbot
    have he := actualFreeQuotientWord_mem_lastLayer X hr a f
    rw [hbot] at he
    exact actualFreeQuotientWord_ne_one_of_nonzero X hr a f hne (Subgroup.mem_bot.mp he)
end ActualOneClass
end InvariantsUniversality.LastLayer1581
end
end

section
open scoped Cardinal BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u
theorem mk_freeMark_le (X : ℕ → Type u) (r : ℕ) {k : Cardinal.{u}}
    (hk : ℵ₀ ≤ k) (hX : ∀ i, Cardinal.mk (X i) ≤ k) :
    Cardinal.mk (FreeMark X (r:=r)) ≤ k := by
  classical
  let e (i : ℕ) : X i ↪ k.out :=
    ((Cardinal.le_def _ _).mp ((hX i).trans_eq (Cardinal.mk_out k).symm)).some
  let m (p : FreeMark X (r:=r)) : ℕ × k.out := (p.1.val,e p.1.val p.2)
  have hm : Function.Injective m := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : i = j := Subtype.ext (congrArg Prod.fst h)
    subst j
    have hx : x = y := (e i.val).injective (congrArg Prod.snd h)
    subst y
    rfl
  apply (Cardinal.mk_le_of_injective hm).trans
  rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.mk_out]
  exact Cardinal.mul_le_of_le hk hk le_rfl
end InvariantsUniversality.LastLayer1581
end
end

section
open scoped BigOperators TensorProduct Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u w

section ConcreteTableGuests

variable {L O : Type u} {r : ℕ} (hr : 0 < r) (T : (Segment 0 r → L) → O)

theorem mk_freeTableGroup_le [Nonempty L] {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hL : Cardinal.mk L ≤ k) : Cardinal.mk (FreeTableGroup hr T) ≤ k :=
  mk_freeNil_quotient_le hk
    (mk_freeMark_le (axesFor L) r hk (fun _ => mk_integralColorBasis_le hk hL)) r _

theorem freeTableGroup_exact_class (x : Segment 0 r → L) :
    lower (FreeTableGroup hr T) r = ⊥ ∧ lower (FreeTableGroup hr T) (r-1) ≠ ⊥ :=
  actualFreeQuotient_nonzero_exact_class (axesFor L) hr (integralColorTable T)
    (fun i => colorBasis (x i)) (by rw [integralColorTable_reads]; exact colorBasis_ne_zero (T x))

end ConcreteTableGuests
end InvariantsUniversality.LastLayer1581
end
end

section
open scoped Cardinal TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups

universe u v w

variable {r : ℕ} (hr : 0 < r) {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
variable (T : Array r a (Slot a))

include ha in
theorem padded_free_size : Cardinal.mk (FreeTableGroup hr (paddedTable hr T)) ≤ a := by
  let _ : Nonempty (Slot a) := slot_nonempty ha
  exact mk_freeTableGroup_le hr (paddedTable hr T) ha (slot_sum_size ha)

def actualFreeTableCode (exactClass : Bool) : FreeClassCode r exactClass a := by
  let C := FreeTableGroup hr (paddedTable hr T)
  let hC := padded_free_size hr ha T
  refine ⟨normalGroup C hC,?_⟩
  let _ : Group (normalGroup C hC).verts := (normalGroup C hC).group
  refine ⟨_,_,freeTableKernel_le_last _ hr _,freeTableKernelNormal _ hr _,⟨normalGroupIso hC⟩,?_⟩
  intro _
  let v : Slot a := zeroSlot ha
  exact (freeTableGroup_exact_class hr (paddedTable hr T) (fun _ => Sum.inr v)).2

/-- The normalized free guest has the same carrier and group as its word presentation. -/
theorem actualFreeTableCode_val (exactClass : Bool) :
    (actualFreeTableCode hr ha T exactClass).val =
      normalGroup (FreeTableGroup hr (paddedTable hr T)) (padded_free_size hr ha T) := rfl
end InvariantsUniversality.LastLayer1581
end
end

set_option autoImplicit false

open scoped Cardinal TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Ch17.JointGroups IU.Root.Packing

universe u

variable {r : ℕ} {a b : Cardinal.{u}}

/-- Decode one actual padded quotient guest in the fixed arbitrary external group. The
size witness, group operations and original mark words are those of the same quotient. -/
theorem actualNormalizedFreePaddedTable_recovers (hr : 0 < r) (ha : ℵ₀ ≤ a)
    (exactClass : Bool) (T : Array r a (Slot a)) (H : BoundedGroup b)
    (h : (actualFreeTableCode hr ha T exactClass).val.receives H) :
    WeakArrayReceives T (lastLayerHostArray H r) := by
  let G : Type u := FreeTableGroup hr (paddedTable hr T)
  let hG : Cardinal.mk G ≤ a := padded_free_size hr ha T
  have hnorm : (normalGroup G hG).receives H := by
    simpa only [actualFreeTableCode_val] using h
  have words : ActualWordTable T G := freeWordPresentation hr T
  exact lastLayerNormalizedHostArray_recovers H T words hG hnorm

/-- The same normalized witness and actual free words turn an external cover into a weak cover. -/
theorem actualFreeExternalCover_gives_weak (hr : 0 < r) (ha : ℵ₀ ≤ a)
    (exactClass : Bool) (q : Cardinal.{u}) :
    actualFreeExternalCover r exactClass a b q → WeakArrayCover r a b q := by
  refine cofinalAt_of_coding (R := WeakArrayReceives (r:=r) (a:=a) (b:=b))
    (S := fun (G : FreeClassCode r exactClass a) (H : BoundedGroup b) => G.val.receives H)
    (fun T => actualFreeTableCode hr ha T exactClass) (fun H => lastLayerHostArray H r) ?_ q
  intro T H h
  exact actualNormalizedFreePaddedTable_recovers hr ha exactClass T H h

theorem actualFreeExternal_of_internal (exactClass : Bool) (q : Cardinal.{u}) :
    actualFreeInternalCover r exactClass a b q → actualFreeExternalCover r exactClass a b q :=
  cofinalAt_of_coding (fun G : FreeClassCode r exactClass a => G)
    (fun H : FreeClassCode r exactClass b => H.val) (fun _ _ h => h) q

end InvariantsUniversality.LastLayer1581

end

set_option autoImplicit false

open scoped Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

/-- The two free-group equalities of the original printed §15.8.1(i),
with the original cover-number definitions expanded and no path-arm premises. -/
theorem printed_1581_exact_free_arm_width {r : ℕ} (hr2 : 2 ≤ r)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (exactClass : Bool) :
    sInf {q | actualFreeExternalCover r exactClass a b q} = WeakArrayNumber r a b ∧
      sInf {q | actualFreeInternalCover r exactClass a b q} = WeakArrayNumber r a b := by
  let hr : 0 < r := by omega
  have fUp (q : Cardinal.{u}) : WeakArrayCover r a b q →
      actualFreeInternalCover r exactClass a b q :=
    weakCover_gives_actualFreeInternal hr2 ha hab hpow exactClass
  have fOut (q : Cardinal.{u}) : actualFreeInternalCover r exactClass a b q →
      actualFreeExternalCover r exactClass a b q := actualFreeExternal_of_internal exactClass q
  have fLow (q : Cardinal.{u}) : actualFreeExternalCover r exactClass a b q →
      WeakArrayCover r a b q := actualFreeExternalCover_gives_weak hr ha exactClass q
  have fe : {q | actualFreeExternalCover r exactClass a b q} = {q | WeakArrayCover r a b q} :=
    Set.ext fun q => ⟨fLow q,fun h => fOut q (fUp q h)⟩
  have fi : {q | actualFreeInternalCover r exactClass a b q} = {q | WeakArrayCover r a b q} :=
    Set.ext fun q => ⟨fun h => fLow q (fOut q h),fUp q⟩
  exact ⟨congrArg sInf fe,congrArg sInf fi⟩

#print axioms printed_1581_exact_free_arm_width

end InvariantsUniversality.LastLayer1581

end
