module
public import ECCountPlaneIsolation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
namespace EAC.ResultI.StrictCone.OrdLift16
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open Phase15 Freeze15 Freeze15.Hol Freeze15.Rows FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}
namespace OrdinaryPath
variable (T:OrdinaryPath C Γ)
theorem norm_zero (z:Space (n-B.h)):T.normMap z=0 ↔ C.J (C.read z)=z:=by
  let e:C.read.ker≃L[ℝ]Space (finrank ℝ C.read.ker):=(Module.finBasis ℝ C.read.ker).equivFun.toContinuousLinearEquiv
  have eq:T.normMap z=e ⟨C.N z,T.nk z⟩:=rfl
  rw [eq, map_eq_zero_iff e e.injective]
  change (⟨C.N z,T.nk z⟩:C.read.ker)=0 ↔ C.J (C.read z)=z
  constructor
  · intro h;exact (sub_eq_zero.mp (congrArg Subtype.val h : z-C.J (C.read z)=0)).symm
  · intro h;apply Subtype.ext;change z-C.J (C.read z)=0;rw [h,sub_self]

theorem compl_plane (an:AnalyticAt ℂ L.S (center b)):
    Function.Injective (extendReal C.J) ∧∀w,extendReal T.normMap.toLinearMap (extendReal C.J w)=0:=by
  have lr:Function.LeftInverse C.read C.J:=(C.derivative an).1
  have right:Function.Injective C.J:=lr.injective
  constructor
  · intro w v eq;funext i;apply Complex.ext
    · apply congrFun (f:=realVector w) (g:=realVector v)
      exact right ((extend_read C.J w).1.symm.trans ((congrArg realVector eq).trans (extend_read C.J v).1))
    · apply congrFun (f:=imagVec w) (g:=imagVec v)
      exact right ((extend_read C.J w).2.symm.trans ((congrArg imagVec eq).trans (extend_read C.J v).2))
  intro w
  let u:=extendReal C.J w
  have dead (a:Space 2):T.normMap (C.J a)=0:=(T.norm_zero _).mpr (congrArg C.J ((C.derivative an).1 a))
  have re:=((extend_read T.normMap.toLinearMap u).1.trans (congrArg T.normMap (extend_read C.J w).1)).trans (dead _)
  have im:=((extend_read T.normMap.toLinearMap u).2.trans (congrArg T.normMap (extend_read C.J w).2)).trans (dead _)
  funext i;apply Complex.ext <;> first | exact congrFun re i | exact congrFun im i

end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end

