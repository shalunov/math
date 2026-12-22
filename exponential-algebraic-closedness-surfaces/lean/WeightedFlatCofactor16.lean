module
public import WeightedFlatParts16
public import WeightedResidualAction15
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Flat16
variable {n:ℕ}
theorem d_prod (i:Fin n){f g:Vec n→ℂ}(s:Smooth f)(h:Smooth g):
    dz i (fun x=>f x*g x)=fun x=>dz i f x *g x+f x*dz i g x:=derivSlot_mul false i s h
theorem b_prod (i:Fin n){f g:Vec n→ℂ}(s:Smooth f)(h:Smooth g):
    db i (fun x=>f x*g x)=fun x=>db i f x *g x+f x*db i g x:=derivSlot_mul true i s h
theorem d_add (i:Fin n){f g:Vec n→ℂ}(s:Smooth f)(h:Smooth g):
    dz i (fun x=>f x+g x)=fun x=>dz i f x + dz i g x:=by
  funext x;simp only [dz_eq,StrictCone.dZ,fderiv_fun_add (s.differentiable (by simp) x) (h.differentiable (by simp) x),ContinuousLinearMap.add_apply];ring
theorem l_prod (i j:Fin n){f g:Vec n→ℂ}(s:Smooth f)(h:Smooth g):
    leviCoeff i j (fun x=>f x*g x)=fun x=>leviCoeff i j f x*g x+db j f x*dz i g x+dz i f x*db j g x+f x*leviCoeff i j g x:=by
  rw [leviCoeff,b_prod j s h,d_add i ((db_smooth j s).mul h) (s.mul (db_smooth j h)),d_prod _ (db_smooth _ s) h,d_prod _ s (db_smooth _ h)]
  funext x;dsimp only [leviCoeff];ring
theorem d_row (i k j:Fin n){h:Vec n→ℂ}(s:Smooth h):
    dz i (leviCoeff k j h)=dz k (leviCoeff i j h):=dzdz_comm i k (db_smooth j s)
theorem b_col (i j l:Fin n){h:Vec n→ℂ}(s:Smooth h):
    db j (leviCoeff i l h)=db l (leviCoeff i j h):=by
  simp only [leviCoeff,←dzdb_comm i j (db_smooth l s),←dzdb_comm i l (db_smooth j s),dbdb_comm j l s]
theorem l_col (i j k l:Fin n){h:Vec n→ℂ}(s:Smooth h):
    leviCoeff i j (leviCoeff k l h)=leviCoeff i l (leviCoeff k j h):=congrArg (dz i) (b_col k j l s)
def form (f h:Vec 2→ℂ)(x:Vec 2):ℂ:=
    leviCoeff 0 0 f x * leviCoeff 1 1 h x - leviCoeff 0 1 f x * leviCoeff 1 0 h x -
    leviCoeff 1 0 f x * leviCoeff 0 1 h x + leviCoeff 1 1 f x * leviCoeff 0 0 h x
theorem cofactor {f h:Vec 2→ℂ}(s:Smooth f)(t:Smooth h)(x:Vec 2):
    leviCoeff 0 0 (fun p=>f p*leviCoeff 1 1 h p) x - leviCoeff 0 1 (fun p=>f p*leviCoeff 1 0 h p) x -
    leviCoeff 1 0 (fun p=>f p*leviCoeff 0 1 h p) x + leviCoeff 1 1 (fun p=>f p*leviCoeff 0 0 h p) x=form f h x:=by
  simp only [l_prod _ _ s (leviCoeff_smooth _ _ t),l_col 0 0 1 1 t,l_col 1 0 0 1 t,
    b_col 1 0 1 t,b_col 0 0 1 t,form]
  linear_combination (db 0 f x)*(congrFun (d_row 0 1 1 t) x) - (db 1 f x)*(congrFun (d_row 0 1 0 t) x)
end EAC.ResultI.Weighted15.Flat16
end
