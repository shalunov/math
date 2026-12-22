module
public import StrictGermComponent15
public import StrictNormalPlace14
public import StrictDiscriminant14
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SeparableDegree

@[expose] public section
noncomputable section
open Set Polynomial IntermediateField
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Normal14
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]
attribute [local instance] FractionRing.liftAlgebra

theorem primitive_clear_fraction (v : FractionRing S) :
    ∃ (w : S) (c : R), c ≠ 0 ∧ algebraMap R _ c * v = algebraMap S _ w := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective S v
  obtain ⟨c,hc,t,ct⟩ := (Algebra.IsIntegral.isIntegral (R := R) b).isAlgebraic.exists_nonzero_dvd hb
  refine ⟨a*t,c,hc,?_⟩
  have nz : algebraMap S (FractionRing S) b ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective S (FractionRing S)).ne (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  rw [← e,IsScalarTower.algebraMap_apply R S (FractionRing S),ct,map_mul,map_mul]
  field_simp [nz]

theorem primitive_in_ring [CharZero R] [Module.Finite R S] :
    ∃ w : S, (FractionRing R)⟮algebraMap S (FractionRing S) w⟯ = ⊤ := by
  let F := FractionRing R
  let L := FractionRing S
  let _ : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective ..)
  obtain ⟨v,hv⟩ := Field.exists_primitive_element (FractionRing R) (FractionRing S)
  obtain ⟨w,c,hc,e⟩ := primitive_clear_fraction (R := R) v
  let β := algebraMap S L w
  let M := F⟮β⟯
  have nz : algebraMap R L c ≠ 0 := by simpa only [map_zero] using (FaithfulSMul.algebraMap_injective R L).ne hc
  have e' : v = β / algebraMap R L c := (eq_div_iff nz).mpr ((mul_comm ..).trans e)
  have cm : algebraMap R L c ∈ M := by
    rw [IsScalarTower.algebraMap_apply R F L]
    exact M.algebraMap_mem _
  refine ⟨w,top_unique ?_⟩
  rw [← hv,adjoin_simple_le_iff,e']
  exact M.div_mem (mem_adjoin_simple_self _ _) cm

/-- Over a single integral primitive coordinate, each regular function is
    polynomial with only a BASE denominator. This produces a finite list of
    denominators for all ambient coordinates, independent of the point. -/
theorem primitive_coordinate_form [CharZero R] [Module.Finite R S] :
    ∃ w : S, ∀ x : S, ∃ c : R, c ≠ 0 ∧ ∃ p : R[X],
      algebraMap R S c*x = aeval w p := by
  let F := FractionRing R
  let L := FractionRing S
  let _ : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective ..)
  obtain ⟨w,prim⟩ := primitive_in_ring (R := R) (S := S)
  let β := algebraMap S L w
  refine ⟨w,fun x => ?_⟩
  have mem : algebraMap S L x ∈ (F⟮β⟯).toSubalgebra := prim ▸ trivial
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (R := F) β)] at mem
  obtain ⟨p,hp⟩ := Algebra.adjoin_mem_exists_aeval F (x := β) mem
  obtain ⟨c,hc,q,eq⟩ := StrictCone.clear_polynomial (R := R) p
  refine ⟨c,hc,q,?_⟩
  apply IsFractionRing.injective S L
  rw [map_mul,← IsScalarTower.algebraMap_apply R S L,← hp]
  have he := congrArg (aeval (R := F) β) eq
  rw [Polynomial.aeval_map_algebraMap,map_mul,aeval_C,← IsScalarTower.algebraMap_apply R F L] at he
  change _ = (IsScalarTower.toAlgHom R S L) (aeval w q)
  exact he.symm.trans (aeval_algHom_apply (IsScalarTower.toAlgHom R S L) w q)

theorem primitive_minpoly_simple [IsIntegrallyClosed R] [CharZero R] (w : S) :
    aeval w (minpoly R w).derivative ≠ 0 := by
  let F := FractionRing R
  let L := FractionRing S
  let β := algebraMap S L w
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions F L (Algebra.IsIntegral.isIntegral (R := R) w)
  have hi : IsIntegral R β := (Algebra.IsIntegral.isIntegral (R := R) w).map (IsScalarTower.toAlgHom R S L)
  have hi' : IsIntegral F β := hi.tower_top
  have sep : (minpoly F β).Separable := (minpoly.irreducible hi').separable
  have non := sep.aeval_derivative_ne_zero (minpoly.aeval F β)
  intro he
  apply non
  rw [show minpoly F β = _ from eq,derivative_map,aeval_map_algebraMap]
  exact (aeval_algHom_apply (IsScalarTower.toAlgHom R S L) w _).trans ((congrArg _ he).trans (map_zero _))

end EAC.ResultI.Normal14
end
