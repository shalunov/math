module
public import WeightedNormalizedSheet16
public import StrictWeightedPersistentPair16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {n:ℕ}
variable {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
theorem edge_read (F:I→Vec n→L[ℂ]ℂ)(G:J→Vec n→L[ℂ]ℂ)(s:Pairs I J):
    readout (edgePolys F G s.1.1 s.1.2 s.2.1 s.2.2)=truePair F G s:=by
  funext x j;fin_cases j <;>simp [readout,edgePolys,truePair]
theorem normalized_persistent_sheet (Q:Ideal A)[Q.IsPrime][IsDiscreteValuationRing (Localization.AtPrime Q)]
    (c:Fin n→A)(t:A)(ord:Irreducible (algebraMap A (Localization.AtPrime Q) t))
    (mn:Q∈(Ideal.span {t}).minimalPrimes)(upper:∀m (v:Fin m→A),AlgebraicIndependent ℂ v→m≤3)
    (pr:ClosedPrime (componentImage Q c))(up:¬AtLeast (componentImage Q c) id 3)
    (F:I→Vec n→L[ℂ]ℂ)(G:J→Vec n→L[ℂ]ℂ)
    (dense:∀f:BP n,(∃x∈componentImage Q c,eval x f≠0)→∃x∈goodReal (componentImage Q c) F G,eval x f≠0):
    ∃s:Pairs I J, Dominant (componentImage Q c) (truePair F G s) ∧
      ∃u:Fin 2→ℝ,∃g:ℂ×Vec 2→Vec n,AnalyticAt ℂ g (0,imagCenter u) ∧
      (∀ᶠw in 𝓝 (0,imagCenter u),truePair F G s (g w)=w.2 ∧∃ω:Places A,ω t=w.1 ∧ω∘c=g w) ∧
      ∀ᶠv in 𝓝 u,realFace F s.1.1 s.1.2 (g (0,imagCenter v)) ∧realFace G s.2.1 s.2.2 (g (0,imagCenter v)):=by
  let S:=componentImage Q c
  let E (s:Pairs I J):=edgePolys F G s.1.1 s.1.2 s.2.1 s.2.2
  let K:Type:={s:Pairs I J//Dominant S (truePair F G s)}
  have data (k:K):∃h:BP n,h∉coordIdeal S ∧ ∀x∈S,eval x h≠0→PhysicalSheet Q c t (E k.val) x:=
    normalized_sheet_guard Q c t ord mn upper (E k.val) (by simpa only [E,edge_read] using k.property)
  choose h hn sheets using data
  let D (s:Pairs I J):BP n:=if d:Dominant S (truePair F G s) then h ⟨s,d⟩ else 1
  have good (s:Pairs I J)(d:Dominant S (truePair F G s)):D s∉coordIdeal S:=by simpa only [D,dif_pos d] using hn ⟨s,d⟩
  obtain ⟨s,dom,x,xs,dx,_,_,u,center,stable⟩:=persistent_real_pair pr up F G dense D good
  have dom':Dominant S (truePair F G s):=dom
  obtain ⟨g,gx,an,frame⟩:=sheets ⟨s,dom'⟩ x xs (by simpa only [D,dif_pos dom'] using dx)
  simp only [E,edge_read,center] at gx an frame
  refine ⟨s,dom,u,g,an,frame.mono (fun w h=>⟨h.1,h.2.2⟩),?_⟩
  let η:=fun v:Fin 2→ℝ=>((0:ℂ),imagCenter v)
  have cont:Continuous η:=by apply Continuous.prodMk continuous_const;apply continuous_pi;intro i;exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))
  have ca:ContinuousAt (g∘η) u:=ContinuousAt.comp (f:=η) (x:=u) (g:=g) an.continuousAt cont.continuousAt
  apply stable (g∘η) ca gx
  exact (cont.continuousAt.tendsto.eventually frame).mono (fun v hv=>⟨hv.2.1 rfl,hv.1⟩)
end EAC.ResultI.Weighted15.Fan
end
