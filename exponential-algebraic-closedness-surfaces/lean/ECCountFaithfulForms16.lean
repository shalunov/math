module
public import ECCountPrintedOldNormal16
public import WeightedLeafDifferential16
@[expose] public section
noncomputable section
open Set Algebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path Count.HP.Path.Forms Count.HP.Path.Relative Leaf16 StrictCone
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem faithful_forms (hq:Generic V q)(sf:Surface V)(st:Strict V)(A:Rows k n)(ai:Indep A)(sat:Sat A)
    (kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2)):
    ∃φ:OldRing q A→ₐ[ℂ]Mero.M,Function.Injective φ ∧ (∀j,φ (mulRead q A j)≠0)∧
      LinearIndependent Mero.M (fun j=>omega (φ (addRead q A j)) (φ (mulRead q A j))):=by
  obtain ⟨η,hol,_,_,inj,nz,log⟩:=original_old_leaf hq sf st A ai sat kp kn lo hi (fun _:Empty=>(1:OldRing q A)) (fun e=>e.elim)
  let φ:=arcHom η hol
  refine ⟨φ,inj,nz,?_⟩
  apply field_log_forms (I:=Unit) (fun _=>Mero.D) (fun z=>by simpa using Mero.constants_exact z) _ _ nz (fun _=>log)
  intro r h
  apply rows_mod_constants hq sf A A ai φ inj r
  simpa only [addRead,rowSlot] using h ()
end EAC.ResultI.Weighted15.Block16
end
