module
public import StrictShellTruncation16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace EAC.ResultI.Weighted15.Shell16
theorem compact_suffices (σ:Fin 6→Measure ℝ) [∀i,IsFiniteMeasure (σ i)] (β e:ℝ)(bp:0<β)
    (support:∀i,σ i (Ioi 0)=0) (flat:σ 4 (Iio e)=0)
    (pos:∀(q:ℚ)(s:Set ℝ),MeasurableSet s→0≤(q:ℝ)^2*(σ 0).real s+2*q*((σ 1).real s-(σ 2).real s)+(σ 3).real s)
    (st:∀g:ℝ→ℝ,ContDiff ℝ ∞ g→HasCompactSupport g→
      angularPair (σ 4) (σ 5) g=β*(∫x,g x ∂σ 0)+(∫x,deriv g x ∂σ 0)-angularPair (σ 1) (σ 2) (deriv g) ∧
      β*angularPair (σ 1) (σ 2) g+angularPair (σ 1) (σ 2) (deriv g)+(∫x,g x ∂σ 3)-(∫x,deriv g x ∂σ 3)=0):σ 3=0:=by
  have full(g:ℝ→ℝ)(tg:ShellTest g):
      angularPair (σ 4) (σ 5) g=β*(∫x,g x ∂σ 0)+(∫x,deriv g x ∂σ 0)-angularPair (σ 1) (σ 2) (deriv g) ∧
      β*angularPair (σ 1) (σ 2) g+angularPair (σ 1) (σ 2) (deriv g)+(∫x,g x ∂σ 3)-(∫x,deriv g x ∂σ 3)=0:=by
    obtain ⟨G,sm,tt⟩:=truncate_tests tg
    have h(i:Fin 6):=tt (σ i) (support i)
    have p(k):=st (G k) (sm k).1 (sm k).2
    have ac i j:=((h i).1).sub (h j).1
    have ad i j:=((h i).2).sub (h j).2
    constructor
    · exact tendsto_nhds_unique (ac 4 5) ((((tendsto_const_nhds (x:=β)).mul (h 0).1).add (h 0).2).sub (ad 1 2) |>.congr' (Eventually.of_forall fun k=>(p k).1.symm))
    · exact tendsto_nhds_unique (((((tendsto_const_nhds (x:=β)).mul (ac 1 2)).add (ad 1 2)).add (h 3).1).sub (h 3).2)
         (tendsto_const_nhds.congr' (Eventually.of_forall fun k=>(p k).2.symm))
  exact shell_measure_zero σ β e bp support flat pos (fun g tg=>(full g tg).1) (fun g tg=>(full g tg).2)
end EAC.ResultI.Weighted15.Shell16
end
