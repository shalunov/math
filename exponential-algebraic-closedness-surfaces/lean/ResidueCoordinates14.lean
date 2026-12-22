module
public import ResidueIdealSpread14
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {n m k : ℕ} {R L K : Type} [CommRing R] [Algebra ℂ R]
    [Field L] [Algebra ℂ L] [Field K] [Algebra ℂ K]

def inverseResidueLift (B : Rows n k) (D : Rows n m) (t : Fin n ⊕ Fin k → R)
    (unit : ∀j, IsUnit (t (.inr j))) : Coord n → LaurentOver R m :=
  Sum.elim (fun i => algebraMap R _ (t (.inl i)))
    (fun i => single (D i) (∏ j, (((unit j).unit ^ (B i j) : Rˣ) : R)))

theorem eval_unit_zpow (φ : R →ₐ[ℂ] L) {x : R} (h : IsUnit x) (j : ℤ) :
    φ ((h.unit ^ j : Rˣ) : R) = (φ x)^j := by
  change ((Units.map φ.toMonoidHom (h.unit^j) : Lˣ) : L) = _
  rw [map_zpow,Units.val_zpow_eq_zpow_val,Units.coe_map,h.unit_spec]
  rfl

theorem inverseResidueLift_map (B : Rows n k) (D : Rows n m) (t : Fin n ⊕ Fin k → R)
    (unit : ∀j, IsUnit (t (.inr j))) (Θ : R →ₐ[ℂ] L) (i : Coord n) :
    mapAlgHom _ Θ (inverseResidueLift B D t unit i) =
      Sum.elim (fun j => algebraMap L _ (Θ (t (.inl j))))
        (fun j => single (D j) (∏ a, (Θ (t (.inr a)))^(B j a))) i := by
  cases i with
  | inl j =>
    change mapRingHom _ Θ.toRingHom (algebraMap R _ _) = _
    exact DFunLike.congr_fun (mapRingHom_comp_algebraMap Θ.toRingHom) _
  | inr j =>
    simp [inverseResidueLift,map_prod,eval_unit_zpow]

theorem inverseResidueLift_val (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (B : Rows n k)
    (D : Rows n m) (T : Subalgebra ℂ (slowField q A)) (t : Fin n ⊕ Fin k → T)
    (unit : ∀j,IsUnit (t (.inr j))) (ht : ∀i,T.val (t i)=slowValue q A i) (i : Coord n) :
    mapAlgHom _ T.val (inverseResidueLift B D t unit i) = inverseCoordinates q A B D i := by
  rw [inverseResidueLift_map]
  simp_rw [ht]
  rfl

theorem inverseResidueLift_place (B : Rows n k) (D : Rows n m) (t : Fin n ⊕ Fin k → R)
    (unit : ∀j,IsUnit (t (.inr j))) (Θ : R →ₐ[ℂ] L) (u : Vec k)
    (hu : ∀j, Θ (t (.inr j)) = algebraMap ℂ L (Complex.exp (u j))) (i : Coord n) :
    mapAlgHom _ Θ (inverseResidueLift B D t unit i) =
      rawResidue B D u (fun j => Θ (t (.inl j))) i := by
  rw [inverseResidueLift_map]
  cases i with
  | inl j => rfl
  | inr j =>
    change single _ _ = single _ _
    congr 1
    rw [← chi_expo]
    simp [chi,expo,hu,map_prod,map_zpow₀]
end EAC.ResultI.Count.HP.Path.Relative
end
