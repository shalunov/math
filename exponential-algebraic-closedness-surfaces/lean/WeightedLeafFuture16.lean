module
public import WeightedLeafFunctionField16
@[expose] public section
noncomputable section
open Set Matrix Algebra Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative StrictCone
variable {n k b:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
/-- On a faithful old leaf all new exponentials are algebraically independent
over the *entire* old function field. -/
theorem future_independent (hq:Generic V q)(sf:Surface V)(A:Rows k n)(U:Rows (k+b) n)(rank:Indep U)
    (cap:trdeg ℂ (OldRing q A)≤(k:Cardinal)+1)(kp:0<k)
    (φ:OldRing q A→ₐ[ℂ]Mero.M)(inj:Function.Injective φ)
    (y:Fin b→Mero.M)(ne:∀j,Fin.append (φ∘mulRead q A) y j≠0)
    (log:∀j,Mero.D (Fin.append (φ∘mulRead q A) y j)=Fin.append (φ∘mulRead q A) y j*Mero.D (φ (rowSlot q A (U j)))):
    ∃L:IntermediateField ℂ Mero.M,(∀a:OldRing q A,φ a∈L) ∧ trdeg ℂ L=trdeg ℂ (OldRing q A) ∧ AlgebraicIndependent L y:=by
  classical
  obtain ⟨L,eq,inc⟩:=func_field_image φ inj
  let j:Fin (k+b):=⟨0,by omega⟩
  let r:Row (k+b):=Pi.single j 1
  have move:Mero.D (φ (rowSlot q A (U j)))≠0:=by
    intro kill
    have z:r=0:=rows_mod_constants hq sf A U rank φ inj r (by simpa [r,Pi.single_apply,ite_mul,Finset.sum_ite_eq'] using kill)
    have bad:=congrFun z j
    simpa [r] using bad
  exact ⟨L,inc,eq,true_leaf_exponentials L (eq ▸ cap) _ _ y (fun i=>inc _) (fun i=>inc _) ne log (rows_mod_constants hq sf A U rank φ inj) j move⟩
end EAC.ResultI.Weighted15.Leaf16
end
