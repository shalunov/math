module
public import ECCountCompactOriginalSlice16
public import ECCountMarkedBox16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone.OrdLift16.OrdinaryPath
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14 Phase15
open EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.StrictCone.Freeze15.Rows
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}(T:OrdinaryPath C Γ)
def diagonal (t:ℝ):Vec (n-B.h):=fun j=>expV (T.shift t) j.succ
theorem diagonal_live (t:ℝ):Torus (T.diagonal t):=fun j=>Complex.exp_ne_zero _
theorem diagonal_affine (t:ℝ)(y:Vec (n-B.h)):diagAffine (expV (T.shift t)) y=T.diagonal t*y:=by
  funext i;simp [diagAffine,OrdinaryPath.diagonal,expV,OrdinaryPath.shift,realShift,negHead,Pi.mul_apply]
theorem diagonal_wave (t:ℝ)(x:Vec n):
    (T.diagonal t)*expo (addMap F.S x)=expo (addMap F.S x-realTranslation (T.physicalAt t)):=by
  funext i
  change Complex.exp (T.shift t i.succ)*Complex.exp (addMap F.S x i)=Complex.exp (addMap F.S x i-((T.physicalAt t i).re:ℂ))
  rw [←Complex.exp_add];congr 1
  simp [OrdinaryPath.shift,realShift,negHead,rho,OrdinaryPath.physicalAt,realVector,sub_eq_add_neg,add_comm]
theorem actual_fiber_equation {τ:Vec 3→CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ}
    (Y:Set (Vec ((n+B.h)+(n-B.h))))(R:ℕ→ℝ)(j:ℕ)(z:Vec 2)
    (slot:baseSlot _ (τ (T.perturb R j z))=Fin.append (T.sourceX R j z) (hVal (B:=B) (T.sourceX R j z)))
    (y:Vec (n-B.h)):
    y∈T.shiftedFiber (τ:=τ) Y R j z ↔rawSlot (B:=B) (T.diagonal (R j)) (T.sourceX R j z) y∈Y:=by
  let c:=T.diagonal (R j)
  have ct:Torus c:=T.diagonal_live (R j)
  have l (u:Vec (n-B.h)):c⁻¹*(c*u)=u:=by funext i;change (c i)⁻¹*((c i)*u i)=u i;field_simp [ct i]
  have r (u:Vec (n-B.h)):c*(c⁻¹*u)=u:=by funext i;change c i*((c i)⁻¹*u i)=u i;field_simp [ct i]
  constructor
  · rintro ⟨x,mem,rfl⟩;rw [T.diagonal_affine];change Fin.append _ (c⁻¹*(c*x))∈Y;rw [l,←slot];exact mem
  · intro mem;refine ⟨c⁻¹*y,?_,(T.diagonal_affine _ _).trans (r y)⟩
    change Fin.append (baseSlot _ _) _ ∈Y;rw [slot];exact mem
end EAC.ResultI.StrictCone.OrdLift16.OrdinaryPath
end

