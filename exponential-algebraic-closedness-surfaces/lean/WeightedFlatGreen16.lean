module
public import WeightedFlatCofactor16
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Flat16
theorem four_integrals (a b c d:Vec 2→ℂ)(ia:Integrable a)(ib:Integrable b)(ic:Integrable c)(id:Integrable d):
    (∫x,a x-b x-c x+d x)=(∫x,a x)-(∫x,b x)-(∫x,c x)+(∫x,d x):=by
  rw [integral_add (f:=fun x=>a x-b x-c x) (g:=d) ((ia.sub ib).sub ic) id,integral_sub (f:=fun x=>a x-b x) (g:=c) (ia.sub ib) ic,integral_sub ia ib]
theorem green {f g h:Vec 2→ℂ}(fs:Smooth f)(gs:Smooth g)(hs:Smooth h)(fc:HasCompactSupport f):
    (∫x,f x*form g h x)=(∫x,g x*form f h x):=by
  let T (i j:Fin 2):=fun x=>f x*leviCoeff i j h x
  have ts i j:Smooth (T i j):=fs.mul (leviCoeff_smooth i j hs)
  have tc i j:HasCompactSupport (T i j):=fc.mul_right
  let C (i j k l:Fin 2):=fun x=>T k l x*leviCoeff i j g x
  let D (i j k l:Fin 2):=fun x=>leviCoeff i j (T k l) x*g x
  have ci i j k l: Integrable (C i j k l):=((ts k l).continuous.mul (leviCoeff_smooth i j gs).continuous).integrable_of_hasCompactSupport (tc k l).mul_right
  have di i j k l: Integrable (D i j k l):=((leviCoeff_smooth i j (ts k l)).continuous.mul gs.continuous).integrable_of_hasCompactSupport (leviCoeff_compact i j (tc k l)).mul_right
  have eq i j k l:(∫x,C i j k l x)=(∫x,D i j k l x):=twice i j (ts k l) gs (tc k l)
  calc _ = ∫x,C 0 0 1 1 x-C 0 1 1 0 x-C 1 0 0 1 x+C 1 1 0 0 x:=by
            apply integral_congr_ae;filter_upwards with x;dsimp only [C,T,form];ring
       _ = ∫x,D 0 0 1 1 x-D 0 1 1 0 x-D 1 0 0 1 x+D 1 1 0 0 x:=by
            rw [four_integrals _ _ _ _ (ci ..) (ci ..) (ci ..) (ci ..),four_integrals _ _ _ _ (di ..) (di ..) (di ..) (di ..)];simp only [eq]
       _ = _:=by
            apply integral_congr_ae;filter_upwards with x
            rw [←cofactor fs hs];dsimp only [D,T];ring
open StrictCone
theorem mixed_form (f h:Vec 2→ℝ)(fs:ContDiff ℝ ∞ f)(hs:ContDiff ℝ ∞ h)(x:Vec 2):
    Fan.mixedLevi f h x (axis 0) (axis 1)=16*form (fun y=>(f y:ℂ)) (fun y=>(h y:ℂ)) x:=by
  simp only [Fan.mixedLevi,←real_leviCoeff _ _ f fs,←real_leviCoeff _ _ h hs,form];ring
theorem mixed_green (f g h:Vec 2→ℝ)(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)(hs:ContDiff ℝ ∞ h)(fc:HasCompactSupport f):
    (∫x,(f x:ℂ)*Fan.mixedLevi g h x (axis 0) (axis 1))=(∫x,(g x:ℂ)*Fan.mixedLevi f h x (axis 0) (axis 1)):=by
  let F:=fun x=>(f x:ℂ);let G:=fun x=>(g x:ℂ);let H:=fun x=>(h x:ℂ)
  have e:=green (Complex.ofRealCLM.contDiff.comp fs) (Complex.ofRealCLM.contDiff.comp gs) (Complex.ofRealCLM.contDiff.comp hs) (fc.comp_left (g:=Complex.ofReal) (by simp))
  rw [show (fun x=>(f x:ℂ)*Fan.mixedLevi g h x (axis 0) (axis 1))=fun x=>(16:ℂ)*(F x*form G H x) from funext fun x=>by rw [mixed_form _ _ gs hs];dsimp only [F,G,H];ring,
      show (fun x=>(g x:ℂ)*Fan.mixedLevi f h x (axis 0) (axis 1))=fun x=>(16:ℂ)*(G x*form F H x) from funext fun x=>by rw [mixed_form _ _ fs hs];dsimp only [F,G,H];ring,
      integral_const_mul,integral_const_mul]
  exact congrArg (fun z:ℂ=>16*z) e
end EAC.ResultI.Weighted15.Flat16
end
