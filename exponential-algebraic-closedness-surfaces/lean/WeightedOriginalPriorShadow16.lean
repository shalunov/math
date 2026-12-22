module
public import WeightedPriorShadow16
public import StrictFirstPlaneDepth16
public import ECCountCompactZeroFloor16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open StrictCone StrictCone.Freeze15 Block16 Leaf16 Leaf16.First
variable {n:ℕ}{V:Set (Point n)}
theorem actual_floor (sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃O:Set Plane,IsOpen O∧planeCenter v∈O∧∀h:Ring w,h≠0→∃g:Plane→ℂ,(∀p,AnalyticAt ℂ g p) ∧
      (∀ᵐp:Plane ∂volume,g p≠0) ∧∀c:ℂ,∀K⊆O,IsCompact K→(∀p∈K,g p≠0)→∃m:ℕ,
        ∀ᶠt:ℂ in 𝓝[≠]0,∀p∈K,exp (-(m:ℝ)*depth t)<‖atom w c (vecClock (t,p)) h 0‖:=by
  obtain ⟨U,op,ctr,go⟩:=compact_zero_floor sf w wb v vi
  have av(p):AnalyticAt ℂ pairVec p:=analyticAt_pi_iff.mpr (fun i=>by fin_cases i;exact analyticAt_fst;exact analyticAt_snd)
  have cv:=continuous_iff_continuousAt.mpr (fun p=>(av p).continuousAt)
  have eq:⇑(MeasurableEquiv.piFinTwo (fun _:Fin 2=>ℂ)).symm=pairVec:=by funext y i;fin_cases i <;>rfl
  have mp:MeasurePreserving pairVec volume volume:=eq ▸ (volume_preserving_piFinTwo (fun _:Fin 2=>ℂ)).symm
  refine ⟨pairVec ⁻¹' U,op.preimage cv,(show pairVec (planeCenter v)∈U by rwa [pairVec_center]),?_⟩
  intro h hn;obtain ⟨m,f,nf,read⟩:=go h hn
  let g:=fun p=>MvPolynomial.eval (pairVec p) f
  have non:∀ᵐx:Vec 2,MvPolynomial.eval x f≠0:=generic_polynomial_ae 2 (fun _=>volume) f nf
  refine ⟨g,fun p=>(evalAt_analytic f (pairVec p)).comp (av p),mp.quasiMeasurePreserving.ae non,?_⟩
  intro c K inc kc no;refine ⟨m,?_⟩
  have u:=read (pairVec '' K) (kc.image cv) (image_subset_iff.mpr inc) (by rintro _ ⟨x,xm,rfl⟩;exact no x xm)
  filter_upwards [u,self_mem_nhdsWithin (a:=(0:ℂ)) (s:={0}ᶜ)] with t fit tn
  intro x xm
  have v:=fit (pairVec x) (mem_image_of_mem _ xm)
  have nn:t≠0:=tn
  have z:jointPhysical w (vecClock (t,x))=restored w t (pairVec x):=rfl
  rw [atom,line_zero,z];exact (log_depth_le_power m nn).trans_lt v
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
