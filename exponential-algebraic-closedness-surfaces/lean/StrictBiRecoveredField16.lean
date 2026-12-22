module
public import StrictBiChartField16
public import ProjectiveChartBirational15
@[expose] public section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.BiProjective16
open Return14 StrictInitial
variable {n m:ℕ}

/-- Rational functions from the actual source recover inside every injective field realization of the two-pivot chart. -/
theorem recover_source (S:Set (Vec n)) (B:Rows m n) (a:Fin n)(b:Fin m)
    {A F:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Field F] [Algebra ℂ F]
    (c:CoordRing S→ₐ[ℂ]F)(ci:Function.Injective c)(f:A→ₐ[ℂ]F)(fi:Function.Injective f)
    (s q:A)(u:Fin n→A)(v:Fin m→A)
    (an:c (variableAt S a)≠0)(bn:blockV B (c∘variableAt S) b≠0)
    (fs:f s=1/c (variableAt S a))(fq:f q=1/blockV B (c∘variableAt S) b)
    (fu:∀i,f (u i)=c (variableAt S i)/c (variableAt S a))
    (fv:∀i,f (v i)=blockV B (c∘variableAt S) i/blockV B (c∘variableAt S) b):
    u a=1 ∧ v b=1 ∧ s≠0 ∧
    ∃g:CoordRing S→ₐ[ℂ]FractionRing A,Function.Injective g ∧
    (∀i,g (variableAt S i)=algebraMap A _ (u i)/algebraMap A _ s) ∧
    (∀i,blockV B (g∘variableAt S) i=algebraMap A _ (v i)/algebraMap A _ q):=by
  have un:u a=1:=fi (by rw [fu,map_one,div_self an])
  have vn:v b=1:=fi (by rw [fv,map_one,div_self bn])
  have sn:s≠0:=fun h=>(div_ne_zero one_ne_zero an) (fs.symm.trans ((congrArg f h).trans (map_zero _)))
  let L:=FractionRing A
  let e:L→ₐ[ℂ]F:=IsFractionRing.liftAlgHom fi
  have ee (x:A):e (algebraMap A L x)=f x:=IsFractionRing.lift_algebraMap fi x
  let x:=fun i=>algebraMap A L (u i)/algebraMap A L s
  have ex i:e (x i)=c (variableAt S i):=by dsimp [x];rw [map_div₀,ee,ee,fu,fs];field_simp
  let π:=Ideal.Quotient.mkₐ ℂ (coordIdeal S)
  have eq:(e.comp (aeval x))=c.comp π:=by ext i;change e (aeval x (X i))=c (variableAt S i);rw [aeval_X,ex]
  have kill (P) (h:P∈coordIdeal S):aeval x P=0:=by
    apply e.injective;rw [map_zero]
    have er:=DFunLike.congr_fun eq P
    change e (aeval x P)=c (Ideal.Quotient.mk _ P) at er;rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,map_zero] at er;exact er
  let g:=Ideal.Quotient.liftₐ (coordIdeal S) (aeval x) kill
  have eg (z:CoordRing S):e (g z)=c z:=by
    obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun eq P
  refine ⟨un,vn,sn,g,fun z w h=>ci ((eg z).symm.trans ((congrArg e h).trans (eg w))),fun i=>aeval_X x i,?_⟩
  intro i;apply e.injective;change e _=e (_ / _);rw [map_div₀,ee,ee,fv,fq,show e (blockV B (g∘variableAt S) i)=_ from blockV_map e.toRingHom _ _ _]
  have co:e.toRingHom∘(g∘variableAt S)=c∘variableAt S:=funext fun j=>eg _
  rw [co];field_simp
end EAC.ResultI.Weighted15.BiProjective16
end
