module
public import ECCountWindowAtIsolation16
public import ECCountMarkedFamilies16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.OrdLift16 StrictCone.Freeze15 StrictCone.Freeze15.Rows Return14 Normal14
variable {n h:ℕ}{V:Set (Point n)}
theorem additive_good (surf:Surface V):
    ∃P:MvPolynomial (Fin n) ℂ,(∃x∈addClosure V,eval x P≠0) ∧
      ∀g:Vec 2→Vec n,∀v,AnalyticAt ℂ g v→Function.Injective (fderiv ℂ g v)→
        (∀ᶠz in 𝓝 v,g z∈addClosure V)→eval (g v) P≠0→Exhausts (addClosure V) g v:=by
  obtain ⟨w,dom⟩:=surf.2.2.1
  apply affine_exhaustion_guard _ (Pivot15.additive_prime surf.1.2.1) ⟨w,?_⟩ (Pivot15.additive_upper surf.2.2.2)
  intro f pf van;apply dom f pf
  intro p pv;exact van _ (fun g pg vanish=>vanish p pv)
theorem additive_guard_slot (H:Rows h n)(base:actualBase V H=productBase (addClosure V) h)(P:MvPolynomial (Fin n) ℂ)
    (live:∃x∈addClosure V,eval x P≠0):
    ∃c:CoordRing (actualBase V H),c≠0 ∧∀(τ:CoordRing (actualBase V H)→ₐ[ℂ]ℂ)(x:Vec n)(y:Vec h),
      baseSlot _ τ=Fin.append x y→τ c=eval x P:=by
  let Q:=rename (fun i:Fin n=>i.castAdd h) P
  have eq (x:Vec n)(y:Vec h):eval (Fin.append x y) Q=eval x P:=by
    rw [show Q=rename (fun i:Fin n=>i.castAdd h) P from rfl,eval_rename]
    rw [show (Fin.append x y ∘ fun i:Fin n=>i.castAdd h)=x from funext (Fin.append_left x y)]
  refine ⟨Ideal.Quotient.mk _ Q,?_,fun τ x y bs=>(baseSlot_poly _ τ Q).trans (bs ▸ eq x y)⟩
  intro zero;obtain ⟨x,xm,nz⟩:=live
  have born:Fin.append x (0:Vec h)∈actualBase V H:=by rw [base];change firstBlock (Fin.append x (0:Vec h))∈addClosure V;rw [first_append];exact xm
  exact nz ((eq x 0).symm.trans ((Ideal.Quotient.eq_zero_iff_mem.mp zero) _ born))
end EAC.ResultI.Phase15
end
