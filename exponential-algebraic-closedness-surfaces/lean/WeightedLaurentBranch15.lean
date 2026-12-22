module
public import WeightedTotalSubstitution15
public import WeightedResidueDimension15
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.HahnSeries.Summable
@[expose] public section
noncomputable section
open Set HahnSeries
namespace EAC.ResultI.Weighted15
open Count.HP.Path.Relative.Slab
variable {n:ℕ} {K:Type} [Field K] {A:Type} [CommRing A] [IsDomain A]

def residueIncl : MvPolynomial (Fin n) K →+* ResidueField K n :=
  (algebraMap (LaurentRing K n) _).comp polynomialIncl

theorem residueIncl_inj : Function.Injective (residueIncl (n:=n) (K:=K)) :=
  (IsFractionRing.injective _ _).comp polyAlgebra_inj

abbrev Branch (K:Type) [Field K] (n:ℕ) := HahnSeries ℤ (ResidueField K n)

/-- The expanded family has one fixed local crossing and one physical t;
the total fraction field embeds, not just individual coordinate expressions. -/
def totalLaurent (w:Fin n→ℕ) (pos:∀i,w i≠0) (ι:A→+*MvPowerSeries (Fin n) K) :
    Polynomial A →+* Branch K n :=
  (ofPowerSeries ℤ _).comp ((PowerSeries.map residueIncl).comp
    ((totalSubst w pos).comp (Polynomial.mapRingHom ι)))

theorem totalLaurent_inj (w:Fin n→ℕ) (pos:∀i,w i≠0) (ι:A→+*MvPowerSeries (Fin n) K)
    (inj:Function.Injective ι) : Function.Injective (totalLaurent w pos ι) :=
  ofPowerSeries_injective.comp ((PowerSeries.map_injective _ residueIncl_inj).comp
    ((total_injective w pos).comp (Polynomial.map_injective _ inj)))

def branchField (w:Fin n→ℕ) (pos:∀i,w i≠0) (ι:A→+*MvPowerSeries (Fin n) K)
    (inj:Function.Injective ι) : FractionRing (Polynomial A) →+* Branch K n :=
  IsFractionRing.lift (totalLaurent_inj w pos ι inj)

theorem branchField_on (w:Fin n→ℕ) (pos:∀i,w i≠0) (ι:A→+*MvPowerSeries (Fin n) K)
    (inj:Function.Injective ι) (f:Polynomial A) :
    branchField w pos ι inj (algebraMap _ _ f) = totalLaurent w pos ι f :=
  IsFractionRing.lift_algebraMap _ _

theorem branch_parameter (w:Fin n→ℕ) (pos:∀i,w i≠0) (ι:A→+*MvPowerSeries (Fin n) K)
    (inj:Function.Injective ι) :
    branchField w pos ι inj (algebraMap (Polynomial A) _ Polynomial.X) = HahnSeries.single 1 1 := by
  rw [branchField_on]
  simp [totalLaurent,total_X]

theorem branch_parameter_order (w:Fin n→ℕ) (pos:∀i,w i≠0) (ι:A→+*MvPowerSeries (Fin n) K)
    (inj:Function.Injective ι) :
    (branchField w pos ι inj (algebraMap (Polynomial A) _ Polynomial.X)).orderTop=1 := by
  rw [branch_parameter,HahnSeries.orderTop_single one_ne_zero]; rfl

/-- Extension across actual rational functions has no vanishing denominator;
in particular it always reflects equalities, including after a common local
denominator has been introduced. -/
theorem branch_fraction (w:Fin n→ℕ) (pos:∀i,w i≠0) (ι:A→+*MvPowerSeries (Fin n) K)
    (inj:Function.Injective ι) (f g:Polynomial A) (hg:g≠0) :
    totalLaurent w pos ι g ≠ 0 ∧
    branchField w pos ι inj (algebraMap _ _ f / algebraMap _ _ g) =
      totalLaurent w pos ι f / totalLaurent w pos ι g := by
  exact ⟨fun h=>hg ((totalLaurent_inj w pos ι inj) (h.trans (map_zero _).symm)),by
    rw [map_div₀,branchField_on,branchField_on]⟩

end EAC.ResultI.Weighted15
end
