module
public import StrictFirstSpreadBasis16
public import WeightedClockDisplays16
@[expose] public section
noncomputable section
open Set Filter Algebra Polynomial
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.First
open Spread Clock
variable (A:Type)[CommRing A][IsDomain A][Algebra ℂ A]
theorem all_displays (x:TF A):Nonempty (Display (physicalMap A).toRingHom x):=by
  apply displays_of_generation _ (physicalMap_inj A) _ x
  intro H h z
  have em(s:CF A):emb (CF A) s∈H:=by
    obtain ⟨p,q,_,eq⟩:=IsFractionRing.div_surjective A s
    have base(a:A):emb (CF A) (algebraMap A _ a)∈H:=by
      have mem:=h (C a);change inc ((C a).map (algebraMap A (CF A)))∈H at mem
      change inc (C ((algebraMap A (CF A)) a))∈H
      simpa only [Polynomial.map_C] using mem
    rw [←eq,map_div₀];exact H.div_mem (base p) (base q)
  have xi:inc (X:(CF A)[X])∈H:=by
    have a:=h (X:A[X]);change inc ((X:A[X]).map _ )∈H at a;simpa only [Polynomial.map_X] using a
  have ok(p:(CF A)[X]):inc p∈H:=by
    induction p using Polynomial.induction_on' with
    | add p q hp hq=>change algebraMap _ _ (p+q)∈H;rw [map_add];exact H.add_mem hp hq
    | monomial i c=>rw [←C_mul_X_pow_eq_monomial];change algebraMap _ _ (_*_)∈H;rw [map_mul,map_pow];exact H.mul_mem (em c) (H.pow_mem xi i)
  obtain ⟨p,q,_,eq⟩:=IsFractionRing.div_surjective (CF A)[X] z
  rw [←eq];exact H.div_mem (ok p) (ok q)
def sourceDisplay (x:TF A):Display (physicalMap A).toRingHom x:=(all_displays A x).some
end EAC.ResultI.Weighted15.Leaf16.First
end

