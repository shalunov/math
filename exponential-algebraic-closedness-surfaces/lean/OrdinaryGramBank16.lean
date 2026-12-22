module
public import OrdinaryComplexOrbit16
public import StrictActualWallCurvature16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal ContDiff ComplexConjugate CompactlySupported Interval
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d e:ℕ} {W:Set (Point (n+1))} {L:Layout W d} {S:Set (Vec p)} {π:Vec p→L[ℂ]Vec 3}
abbrev Obs (p:ℕ):= (Fin p×Fin p×Fin 4) ⊕ ((Fin p→ℚ)×(Fin p→ℚ))
def linRow (v:Vec p):Vec p→L[ℂ]ℂ:=∑i,v i • projRow i
theorem rowVector_lin (v:Vec p):rowVector (linRow v)=v:=by
  funext k;simp [rowVector,linRow,ContinuousLinearMap.sum_apply,proj_axis_eq,mul_ite]
def obsRow:Obs p→Vec p→L[ℂ]ℂ
  | .inl ⟨i,j,k⟩=>TestWeight i j k
  | .inr ⟨a,b⟩=>linRow (ratComplexRow a b)
structure GramBank (U:Ultrafilter ℕ)(C:Catalogue L)(A:Rows 2 (n+1))(R:Branch p (n+1))(B:TraceBank S π) where
  ν:Obs p→Measure (Vec p)
  regular:∀s,(ν s).Regular
  locallyFinite:∀s,IsFiniteMeasureOnCompacts (ν s)
  μ:Measure (Vec p)
  finite:IsFiniteMeasure μ
  D:Obs p→Vec p→ℝ
  positive:∀s x,0≤D s x
  localD:∀s,LocallyIntegrable (D s) μ
  evalReal:∀s (f:Vec p→ℝ),(∫x,D s x*f x ∂μ)=∫x,f x ∂ν s
  evalComplex:∀s (f:Vec p→ℂ),(∫x,(D s x:ℂ)*f x ∂μ)=∫x,f x ∂ν s
  timeC:∀s (f:Vec p→ℂ),Continuous f→HasCompactSupport f→Continuous (fun t:ℝ=>∫x,f x ∂measureRow C A R B (Real.exp (-t)) (obsRow s))
  limits:∀s (f:Vec p→ℂ),Continuous f→HasCompactSupport f→Tendsto (fun k:ℕ=>complexMean (fun t=>∫x,f x ∂measureRow C A R B (Real.exp (-t)) (obsRow s)) ((k:ℝ)+1)) U (𝓝 (∫x,f x ∂ν s))
  scale:∀s (g:C_c(Vec p,ℝ))(a:ℝ),0<a→(∫x,g x ∂ν s)=a^4*(∫x,g ((a:ℂ) • x) ∂ν s)
theorem actual_gramBank (pr:ClosedPrime S)(up:¬AtLeast S id 4)(cone:∀a:ℂ,a≠0→∀x∈S,a • x∈S)
    (C:Catalogue L)(A:Rows 2 (n+1))(R:Branch p (n+1))(B:TraceBank S π)(U:Ultrafilter ℕ)(late:(U:Filter ℕ)≤atTop):
    Nonempty (GramBank U C A R B):=by
  choose ν reg fin tests scale using fun s=>actual_row_log pr up cone C A R B (obsRow s) U late
  obtain ⟨μ,fm,D,_,non,dl,re,co⟩:=countable_measure_densities ν fin
  exact ⟨⟨ν,reg,fin,μ,fm,D,non,dl,re,co,fun s f gc gk=>(tests s f gc gk).1,fun s f gc gk=>(tests s f gc gk).2,scale⟩⟩
variable {U:Ultrafilter ℕ}{C:Catalogue L}{A:Rows 2 (n+1)}{R:Branch p (n+1)}{B:TraceBank S π}
def GramBank.M (G:GramBank U C A R B)(i j:Fin p)(x:Vec p):ℂ:=
  ∑k:Fin 4,polarWeight k*(G.D (.inl (i,j,k)) x:ℂ)
theorem GramBank.localM (G:GramBank U C A R B)(i j:Fin p):LocallyIntegrable (G.M i j) G.μ:=by
  apply locallyIntegrable_iff.mpr;intro K kc;apply integrable_finsetSum;intro k _
  exact ((G.localD (.inl (i,j,k))).integrableOn_isCompact kc).ofReal.const_mul _
theorem GramBank.matrix_eval (G:GramBank U C A R B)(i j:Fin p)(f:Vec p→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):
    (∫x,f x*G.M i j x ∂G.μ)=∑k:Fin 4,polarWeight k*∫x,f x ∂G.ν (.inl (i,j,k)):=by
  let term:=fun (k:Fin 4) x=>f x*(G.D (.inl (i,j,k)) x:ℂ)
  have int (k:Fin 4):Integrable (term k) G.μ:=by
    have z:LocallyIntegrable (fun x=>(G.D (.inl (i,j,k)) x:ℂ)) G.μ:=locallyIntegrable_iff.mpr (fun K kc=>((G.localD _).integrableOn_isCompact kc).ofReal)
    exact z.integrable_smul_left_of_hasCompactSupport fc fk
  have ev (k:Fin 4):(∫x,term k x ∂G.μ)=∫x,f x ∂G.ν (.inl (i,j,k)):=by
    rw [←G.evalComplex];apply integral_congr_ae;exact ae_of_all _ (fun x=>mul_comm ..)
  have eq:(fun x=>f x*G.M i j x)=fun x=>∑k:Fin 4,polarWeight k*term k x:=by
    funext x;simp only [GramBank.M,Finset.mul_sum,term];apply Finset.sum_congr rfl;intro k _;ring
  rw [eq,integral_finsetSum _ (fun k _=>(int k).const_mul _)];simp only [integral_const_mul,ev]
end EAC.ResultI.StrictCone.Newton16
end
