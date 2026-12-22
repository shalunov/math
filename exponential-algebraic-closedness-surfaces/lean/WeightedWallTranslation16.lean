module
public import WeightedCylTranslation16
public import WeightedSmoothDensity16
public import WeightedPositiveDisplacement16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical CompactlySupported ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open Shell16
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem shifted_wall (A:I→Vec n→L[ℂ]ℂ)(s:I→ℝ)(ε c:ℝ)(x:Vec (n+1)):
    wall (displace A s) ε (motionShift n c x)=wall (displace A s) ε x:=by
  have eq(i:I):imaginary (displace A s) i (motionShift n c x)=imaginary (displace A s) i x:=by
    change ((displace A s i) ((timePair (c:ℂ) 0)+x)).im=((displace A s i) x).im
    rw [map_add,Complex.add_im,displace_apply,map_zero,zero_add,Complex.mul_im];simp
  simp only [wall,potential,partition,terms,eq]

theorem shifted_wall_coeff (A:I→Vec n→L[ℂ]ℂ)(s:I→ℝ)(ε c:ℝ)(x:Vec (n+1))(i j:Fin (n+1)):
    leviCoeff i j (wall (displace A s) ε) (motionShift n c x)=leviCoeff i j (wall (displace A s) ε) x:=by
  let f:=wall (displace A s) ε
  have e:=levi_affine_open (timePair (c:ℂ) 0) (fun _:Fin (n+1)=>1) (fun j=>one_ne_zero) f f 1 0 isOpen_univ
    (fun y _=>(wall_smooth _ _).contDiffAt) (fun y _=>(wall_smooth _ _).contDiffAt)
    (fun y _=>by simpa only [one_mul,add_zero,←motion_shift_affine] using shifted_wall A s ε c y) (mem_univ x) i j
  simpa only [←motion_shift_affine,Complex.ofReal_one,one_mul] using e

theorem action_translate (S:Set (Vec n))(π:Vec n→Vec 2)(p q:Fin (n+1))(f:Vec (n+1)→ℂ)
    (A:I→Vec n→L[ℂ]ℂ)(s:I→ℝ)(B:J→Vec n→L[ℂ]ℂ)(t:J→ℝ)(ε δ c:ℝ):
    leviAction (cylinder S) (cylProjection π) (fun _:Fin 1=>X p) (fun _=>X q) f (wall (displace A s) ε) (wall (displace B t) δ)=
    leviAction (cylinder S) (cylProjection π) (fun _:Fin 1=>X p) (fun _=>X q) (f∘motionShift n c) (wall (displace A s) ε) (wall (displace B t) δ):=by
  unfold leviAction
  refine Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun i _=>?_
  simp only [pick_triple]
  rw [pick_cycle_translate S π (tripleIndex i k p) (tripleIndex j l q) _ c]
  apply congrArg (cycleCoeff _ _ _ _);funext x;simp only [Function.comp_apply,shifted_wall_coeff]

theorem wall_translate (S:Set (Vec n))(π:Vec n→Vec 2)(p q:Fin (n+1))(f:Vec (n+1)→ℂ)
    (A:I→Vec n→L[ℂ]ℂ)(s:I→ℝ)(B:J→Vec n→L[ℂ]ℂ)(t:J→ℝ)(c:ℝ):
    wallCurrent (cylinder S) (cylProjection π) (fun _:Fin 1=>X p) (fun _=>X q) f (displace A s) (displace B t)=
    wallCurrent (cylinder S) (cylProjection π) (fun _:Fin 1=>X p) (fun _=>X q) (f∘motionShift n c) (displace A s) (displace B t):=by
  unfold wallCurrent;exact congrArg (limUnder atTop) (funext fun m=>action_translate S π p q f A s B t (width m) (width m) c)

theorem matrix_translate {S:Set (Vec n)} (pr:ClosedPrime S)(up:¬AtLeast S id 3)(P:Fin 2→Normal14.BP n)
    (dom:Dominant S (fun x i=>eval x (P i))) (A:I→Vec n→L[ℂ]ℂ)(s:I→ℝ)(B:J→Vec n→L[ℂ]ℂ)(t:J→ℝ)
    (R:MatrixRealization (displacedThree pr up P dom A B s t)) (p q:Fin (n+1))(c:ℝ)(g:C_c(Vec (n+1),ℝ)):
    (∫x,(g x:ℂ)*R.M p q x ∂R.μ)=∫x,(g (motionShift n c x):ℂ)*R.M p q x ∂R.μ:=by
  rw [←one_mul (∫x,(g (motionShift n c x):ℂ)*R.M p q x ∂R.μ)]
  apply cov_continuous_test _ _ (R.Mlocal p q) _ _ _ g
  intro h hs hk
  let f:=fun x=>(h x:ℂ)
  have fs:Smooth f:=Complex.ofRealCLM.contDiff.comp hs
  have fc:HasCompactSupport f:=hk.comp_left Complex.ofReal_zero
  have ts:ContDiff ℝ ∞ (motionShift n c):=contDiff_const.add contDiff_id
  change (∫x,f x*R.M p q x ∂R.μ)=1*(∫x,(f∘motionShift n c) x*R.M p q x ∂R.μ)
  rw [one_mul,←R.represents p q f fs fc,←R.represents p q (f∘motionShift n c) (fs.comp ts) (fc.comp_homeomorph _)]
  exact wall_translate S (fun x i=>eval x (P i)) p q f A s B t c
end EAC.ResultI.Weighted15.Fan
end
