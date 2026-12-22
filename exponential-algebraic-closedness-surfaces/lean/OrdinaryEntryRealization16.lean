module
public import OrdinaryGramBank16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal ContDiff ComplexConjugate CompactlySupported Interval
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d e:ℕ} {W:Set (Point (n+1))} {L:Layout W d} {S:Set (Vec p)} {π:Vec p→L[ℂ]Vec 3}
variable {U:Ultrafilter ℕ}{C:Catalogue L}{A:Rows 2 (n+1)}{R:Branch p (n+1)}{B:TraceBank S π}
theorem GramBank.entryMeans (G:GramBank U C A R B)(pr:ClosedPrime S)(up:¬AtLeast S id 4)(m:Model W e):
    EntryMeans U S π (C.matrixField A R) (matrixAction G.μ G.M 4):=by
  let V:=fun i j (k:Fin 4)(f:Vec p→ℂ)(s:ℝ)=>∫x,f x ∂measureRow C A R B (Real.exp (-s)) (TestWeight i j k)
  have str (i j:Fin p)(f:Vec p→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):
      (fun s:ℝ=>fourEntry S π (C.matrixField A R (Real.exp (-s))) i j f)=fun s=>4*∑k:Fin 4,polarWeight k*V i j k f s:=
    funext fun s=>entry_measures pr up B C m A R (Real.exp_pos _) i j f fc fk
  have ct (i j:Fin p)(k:Fin 4)(f:Vec p→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):Continuous (V i j k f):=
    G.timeC (.inl (i,j,k)) f fc fk
  refine ⟨?_,?_⟩
  · intro i j f fc fk a b;rw [str i j f fc fk];exact ((continuous_finsetSum _ (fun k _=>(ct i j k f fc fk).const_mul _)).const_mul _).intervalIntegrable ..
  intro i j f fc fk
  let A':=fun k:Fin 4=>∫x,f x ∂G.ν (.inl (i,j,k))
  have lim (k:Fin 4):Tendsto (fun l:ℕ=>complexMean (V i j k f) ((l:ℝ)+1)) U (𝓝 (A' k)):=G.limits (.inl (i,j,k)) f fc fk
  rw [matrixAction,G.matrix_eval i j f fc fk]
  apply ((tendsto_finsetSum Finset.univ (fun k _=>(lim k).const_mul (polarWeight k))).const_mul (4:ℂ)).congr
  intro l;rw [str i j f fc fk,complexMean_mul,complexMean_sum _ _ (fun k=>((ct i j k f fc fk).const_mul _).intervalIntegrable ..)]
  simp only [complexMean_mul]
theorem gram_row_action (pr:ClosedPrime S)(up:¬AtLeast S id 4)(m:Model W e)(C:Catalogue L)(A:Rows 2 (n+1))(R:Branch p (n+1))(B:TraceBank S π)
    {ε:ℝ}(ep:0<ε)(a:Vec p→L[ℂ]ℂ)(f:Vec p→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):
    Weighted15.rowForm (fun i j=>fourEntry S π (C.matrixField A R ε) i j f) (rowVector a) (rowVector a)=
       4*(∫x,f x ∂measureRow C A R B ε a):=by
  let b:=rowVector a
  let D:=fun (k:PairIx p)=>plottedTest (S:=S) π C A R ε (projRow k.1) (projRow k.2) f
  let h:=fun (k:PairIx p)=>b k.1*conj (b k.2)
  have repr:plottedTest (S:=S) π C A R ε a a f=fun u=>∑k:PairIx p,h k*D k u:=by
    funext u;by_cases yes:Nonempty (FiberFrame S π u)
    · simp only [plottedTest,D,frameTrace,dif_pos yes]
      have item (j:(Classical.choice yes).J): f ((Classical.choice yes).g j u)*liftedAction C A R ε a a ((Classical.choice yes).g j) u=
         ∑k:PairIx p,h k*(f ((Classical.choice yes).g j u)*liftedAction C A R ε (projRow k.1) (projRow k.2) ((Classical.choice yes).g j) u):=by
        rw [liftedAction_expand C m A R ep a a _ _ ((Classical.choice yes).good.self_of_nhds.1 j)]
        simp only [Weighted15.rowForm,Fintype.sum_prod_type,Finset.mul_sum,h,b]
        apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro l _;ring
      simp only [item,Finset.mul_sum];exact Finset.sum_comm
    · simp [plottedTest,D,frameTrace,yes]
  have T (k:PairIx p):=gram_entry pr up π C m A R ep k.1 k.2 f fc fk
  have q:=(gram_measure pr up C m A R B ep a f fc fk).2
  rw [repr,integral_finsetSum _ (fun k _=>(T k).1.const_mul _)] at q
  rw [←q];simp only [integral_const_mul,D,(T _).2,Fintype.sum_prod_type,h,b,Weighted15.rowForm]
end EAC.ResultI.StrictCone.Newton16
end
