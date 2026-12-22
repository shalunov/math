module
public import OrdinaryTimeTransport16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal ContDiff ComplexConjugate CompactlySupported
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p d n:ℕ}{W:Set (Point (n+1))}{L:Layout W d}{C:Catalogue L}{X:Set (Vec (n+1))}
   {π:Vec (n+1)→L[ℂ]Vec 2}{B:TraceBank (cylinder X) (cylinderLinear π)}{A:Rows 2 (n+1)}
   {U:Ultrafilter ℕ}{R:Branch ((n+1)+1) (n+1)}
theorem GramBank.translate_test (G:GramBank U C A R B)(s:Obs ((n+1)+1))(b:ℝ)(f:Vec ((n+1)+1)→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):
    (∫x,f (x+timeOffset (n+1) b) ∂G.ν s)=∫x,f x ∂G.ν s:=by
  let T:=Homeomorph.addRight (timeOffset (n+1) b)
  have tc:Continuous (f∘T):=fc.comp T.continuous
  have tk:HasCompactSupport (f∘T):=fk.comp_homeomorph T
  have eq(t:ℝ):(∫x,(f∘T) x ∂measureRow C A R B (Real.exp (-t)) (obsRow s))=∫x,f x ∂measureRow C A R B (Real.exp (-t)) (obsRow s):=by
    let μ:=measureRow C A R B (Real.exp (-t)) (obsRow s)
    have same:μ.map T=μ:=C.component_time_shift X B (commonQ C A) R (cellFrame A C R (obsRow s)) _ b
    calc _=∫x,f x ∂μ.map T:=(integral_map T.continuous.aemeasurable fc.aestronglyMeasurable).symm
         _=_:=by rw [same]
  have one:=G.limits s (f∘T) tc tk
  simp_rw [eq] at one
  exact tendsto_nhds_unique one (G.limits s f fc fk)
theorem GramBank.translate_matrix (G:GramBank U C A R B)(i j:Fin ((n+1)+1))(b:ℝ)(f:Vec ((n+1)+1)→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):
    (∫x,f (x+timeOffset (n+1) b)*G.M i j x ∂G.μ)=∫x,f x*G.M i j x ∂G.μ:=by
  let T:=Homeomorph.addRight (timeOffset (n+1) b)
  change (∫x,(f∘T) x * G.M i j x ∂G.μ)=_
  rw [G.matrix_eval i j (f∘T) (fc.comp T.continuous) (fk.comp_homeomorph T),G.matrix_eval i j f fc fk]
  apply Finset.sum_congr rfl;intro k _;rw [show (∫x,(f∘T) x ∂G.ν (.inl (i,j,k)))= _ from G.translate_test _ b f fc fk]
end EAC.ResultI.StrictCone.Newton16
end
