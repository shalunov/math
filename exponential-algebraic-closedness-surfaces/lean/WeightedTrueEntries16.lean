module
public import WeightedDilationRows16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical CompactlySupported ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open Shell16
variable {n:ℕ} {I:Type} {J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def cylIndex (r:Fin 2→Fin n):Fin 3→Fin (n+1):=Fin.cons 0 (fun i=>(r i).succ)
theorem cylCoord (r:Fin 2→Fin n)(x:Vec (n+1))(i:Fin 3):
    cylProjection (fun z j=>eval z (coordBase r j)) x i=x (cylIndex r i):=by
  refine Fin.cases rfl (fun j=>?_) i;exact coord_base r _ j

theorem geometric_scale (K:RadiusLaw n){S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)
    (r:Fin 2→Fin n)(dom:Dominant S (fun z j=>eval z (coordBase r j)))
    (act:∀x∈S,∀t:ℂ,t≠0→weightScale K.w t x∈S)
    (A:I→Vec n→L[ℂ]ℂ)(a:I→ℝ)(aw:GlobalWeights K.w K.a A)
    (B:J→Vec n→L[ℂ]ℂ)(b:ℕ)(bw:GlobalWeights K.w b B)(p q:Fin (n+1))(c:ℝ)
    (f:Vec (n+1)→ℂ)(fs:Smooth f)(fk:HasCompactSupport f):
    let T:=displacedThree pr up (coordBase r) dom A B a 0
    wallCurrent T.V T.π (fun _:Fin 1=>X p) (fun _=>X q) f T.A T.B=
     (Real.exp ((1+(b:ℝ)/K.a)*c)*motionD K.w K.a c p*motionD K.w K.a c q:ℂ)*
       wallCurrent T.V T.π (fun _:Fin 1=>X p) (fun _=>X q) (f∘K.dilate c) T.A T.B:=by
  intro T
  let d:=motionD K.w K.a c
  let U:=coordEquiv (fun i=>(d (cylIndex r i):ℂ)) (fun i=>Complex.ofReal_ne_zero.mpr (motion_pos _ _ _ _).ne')
  have sq (x:Vec (n+1)):T.π (coordDil (fun i=>(d i:ℂ)) x)=U (T.π x):=by
    funext i
    change cylProjection (fun z j=>eval z (coordBase r j)) (coordDil (fun j=>(d j:ℂ)) x) i=(d (cylIndex r i):ℂ)*cylProjection (fun z j=>eval z (coordBase r j)) x i
    rw [cylCoord,cylCoord,coordDil_apply]
  have pol (i:Fin (n+1))(x:Vec (n+1)):
       eval (coordDil (fun j=>(d j:ℂ)) x) (X i)=(d i:ℂ)*eval x (X i):=by simp [coordDil_apply]
  have g:=wall_current_dilation T.prime T.prime T.upper T.upper T.closed T.closed d
    (fun i=>Complex.ofReal_ne_zero.mpr (motion_pos _ _ _ _).ne') U (cyl_motion_mem K act c) (fun x _=>sq x)
    (fun _:Fin 1=>X p) (fun _:Fin 1=>X q) (fun _=>(d p:ℂ)) (fun _=>(d q:ℂ)) (fun _=>pol p) (fun _=>pol q)
    T.A T.B (Real.exp c) (Real.exp (((b:ℝ)/K.a)*c)) (Real.exp_pos _) (Real.exp_pos _)
    (dil_displaced K A a aw c) (dil_stationary K B b bw c) f fs fk
  have eq:(Real.exp c:ℂ)*(Real.exp (((b:ℝ)/K.a)*c):ℝ)=((Real.exp ((1+(b:ℝ)/K.a)*c):ℝ):ℂ):=by
    rw [←Complex.ofReal_mul,←Real.exp_add];congr 2;ring
  have ff:(fun x=>f (coordDil (fun i=>(d i:ℂ)) x))=f∘K.dilate c:=rfl
  simpa only [ff,Fin.prod_univ_one,Complex.conj_ofReal,eq,Function.comp_apply,d] using g

theorem coordinate_entryLaws (K:RadiusLaw n){S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)
    (r:Fin 2→Fin n)(dom:Dominant S (fun z j=>eval z (coordBase r j)))
    (act:∀x∈S,∀t:ℂ,t≠0→weightScale K.w t x∈S)(A:I→Vec n→L[ℂ]ℂ)(a:I→ℝ)(aw:GlobalWeights K.w K.a A)
    (B:J→Vec n→L[ℂ]ℂ)(b:ℕ)(bw:GlobalWeights K.w b B)
    (R:MatrixRealization (displacedThree pr up (coordBase r) dom A B a 0)):
    EntryLaws K R.μ R.M ((b:ℝ)/K.a):=by
  constructor
  · intro c i j;exact matrix_translate pr up (coordBase r) dom A a B 0 R i j c
  · intro c i j g
    apply cov_continuous_test _ _ (R.Mlocal i j) _ _ _ g
    intro h hs hk
    let f:=fun x=>(h x:ℂ)
    have fs:Smooth f:=Complex.ofRealCLM.contDiff.comp hs
    have fc:HasCompactSupport f:=hk.comp_left Complex.ofReal_zero
    have ts:ContDiff ℝ ∞ (K.dilate c):=((coordEquiv (fun i=>(motionD K.w K.a c i:ℂ)) (fun i=>Complex.ofReal_ne_zero.mpr (motion_pos _ _ _ _).ne')).toContinuousLinearMap.restrictScalars ℝ).contDiff
    change (∫x,f x*R.M i j x ∂R.μ)=_*(∫x,(f∘K.dilate c) x*R.M i j x ∂R.μ)
    rw [←R.represents i j f fs fc,←R.represents i j (f∘K.dilate c) (fs.comp ts) (fc.comp_homeomorph _)]
    exact geometric_scale K pr up r dom act A a aw B b bw i j c f fs fc
end EAC.ResultI.Weighted15.Fan
end
