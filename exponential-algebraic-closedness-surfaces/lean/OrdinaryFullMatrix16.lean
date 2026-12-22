module
public import OrdinaryEntryRealization16
public import WeightedDensityEquality15
public import WeightedRowGram15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal ContDiff ComplexConjugate CompactlySupported Interval
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d e:ℕ} {W:Set (Point (n+1))} {L:Layout W d} {S:Set (Vec p)} {π:Vec p→L[ℂ]Vec 3}
variable {U:Ultrafilter ℕ}{C:Catalogue L}{A:Rows 2 (n+1)}{R:Branch p (n+1)}{B:TraceBank S π}
def GramBank.form (G:GramBank U C A R B)(a:Vec p)(x:Vec p):ℂ:=
  Weighted15.rowForm (fun i j=>G.M i j x) a a
theorem GramBank.form_local (G:GramBank U C A R B)(a:Vec p):LocallyIntegrable (G.form a) G.μ:=by
  apply locallyIntegrable_iff.mpr;intro K kc
  change Integrable (fun x=>∑i,∑j,(a i*conj (a j))*G.M i j x) (G.μ.restrict K)
  apply integrable_finsetSum;intro i _;apply integrable_finsetSum;intro j _
  exact ((G.localM i j).integrableOn_isCompact kc).const_mul _
theorem GramBank.form_eval (G:GramBank U C A R B)(a:Vec p)(f:Vec p→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):
    (∫x,f x*G.form a x ∂G.μ)=Weighted15.rowForm (fun i j=>∫x,f x*G.M i j x ∂G.μ) a a:=by
  let c:=fun i j=>a i*conj (a j)
  let h:=fun (i j:Fin p) x=>f x*G.M i j x
  have it i j: Integrable (h i j) G.μ:=(G.localM i j).integrable_smul_left_of_hasCompactSupport fc fk
  have eq:(fun x=>f x*G.form a x)=fun x=>∑i,∑j,c i j*h i j x:=by
    funext x;simp only [GramBank.form,Weighted15.rowForm,Finset.mul_sum,c,h];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  rw [eq,integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>(it i j).const_mul _))]
  apply Finset.sum_congr rfl;intro i _;rw [integral_finsetSum _ (fun j _=>(it i j).const_mul _)];simp only [integral_const_mul];rfl
theorem GramBank.obs_form (G:GramBank U C A R B)(pr:ClosedPrime S)(up:¬AtLeast S id 4)(m:Model W e)(s:Obs p):
    G.form (rowVector (obsRow s))=ᵐ[G.μ]fun x=>(G.D s x:ℂ):=by
  let a:=rowVector (obsRow s)
  have localD:LocallyIntegrable (fun x=>(G.D s x:ℂ)) G.μ:=locallyIntegrable_iff.mpr fun K kc=>((G.localD s).integrableOn_isCompact kc).ofReal
  apply ae_complex_of_cc G.μ (G.form_local a) localD
  intro g
  let f:=fun x=>(g x:ℂ)
  have fc:Continuous f:=Complex.continuous_ofReal.comp g.continuous
  have fk:HasCompactSupport f:=g.hasCompactSupport.comp_left Complex.ofReal_zero
  let F:=fun (i j:Fin p) t=>fourEntry S π (C.matrixField A R (Real.exp (-t))) i j f
  let V:=fun t:ℝ=>∫x,f x ∂measureRow C A R B (Real.exp (-t)) (obsRow s)
  let Q:=fun i j=>∫x,f x*G.M i j x ∂G.μ
  let h:=fun (k:PairIx p)=>a k.1*conj (a k.2)
  have E:=G.entryMeans pr up m
  have it (k:PairIx p) (T:ℝ):IntervalIntegrable (F k.1 k.2) volume 0 T:=E.integ k.1 k.2 f fc fk 0 T
  have lim (k:PairIx p):Tendsto (fun l:ℕ=>complexMean (F k.1 k.2) ((l:ℝ)+1)) U (𝓝 (4*Q k.1 k.2)):=E.lim k.1 k.2 f fc fk
  have hv:Tendsto (fun l:ℕ=>complexMean V ((l:ℝ)+1)) U (𝓝 (∫x,f x ∂G.ν s)):=G.limits s f fc fk
  have eq(t:ℝ):(∑k:PairIx p,h k*F k.1 k.2 t)=4*V t:=by
    simpa only [Fintype.sum_prod_type,h,F,a,Weighted15.rowForm,V] using gram_row_action pr up m C A R B (Real.exp_pos _) (obsRow s) f fc fk
  have l₁:=tendsto_finsetSum Finset.univ (fun (k:PairIx p) _=>(lim k).const_mul (h k))
  have l₂:=hv.const_mul (4:ℂ)
  have z:(∑k:PairIx p,h k*(4*Q k.1 k.2))=4*∫x,f x ∂G.ν s:=by
    apply tendsto_nhds_unique l₁ (l₂.congr _);intro l
    calc 4*complexMean V ((l:ℝ)+1)=complexMean (fun t=>∑k:PairIx p,h k*F k.1 k.2 t) ((l:ℝ)+1):=by simp only [eq,complexMean_mul]
         _=_:=by
           rw [complexMean_sum _ _ (fun k=>(it k _).const_mul _)];simp only [complexMean_mul]
  have obs:Weighted15.rowForm Q a a=∫x,f x ∂G.ν s:=by
    have eval: (∑k:PairIx p,h k*(4*Q k.1 k.2))=4*Weighted15.rowForm Q a a:=by
      simp only [Fintype.sum_prod_type,Weighted15.rowForm,Finset.mul_sum,h];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
    rw [eval] at z;exact mul_left_cancel₀ (by norm_num:(4:ℂ)≠0) z
  change (∫x,f x*G.form a x ∂G.μ)=∫x,f x*(G.D s x:ℂ) ∂G.μ
  rw [G.form_eval a f fc fk,show Weighted15.rowForm Q a a= _ from obs,←G.evalComplex]
  exact integral_congr_ae (ae_of_all _ (fun x=>mul_comm ..))
theorem GramBank.full_positive (G:GramBank U C A R B)(pr:ClosedPrime S)(up:¬AtLeast S id 4)(m:Model W e):
    ∀ᵐx ∂G.μ,∀v:Vec p,PositiveValue (Weighted15.rowForm (fun i j=>G.M i j x) v v):=by
  apply full_row_positivity;intro u v
  have z:=G.obs_form pr up m (.inr (u,v));simp only [obsRow,rowVector_lin] at z
  filter_upwards [z] with x hx
  change PositiveValue (G.form (ratComplexRow u v) x);rw [hx]
  exact ⟨Complex.ofReal_im _,G.positive _ _⟩
end EAC.ResultI.StrictCone.Newton16
end
