module
public import ECCountLocalArgument16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric MvPolynomial
open scoped ComplexConjugate Function ENNReal
namespace EAC.ResultI.Weighted15
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 Wronskian16
variable {m p n b k:ℕ}

def rotor (h:Bool):ℂ:=if h then -1 else 1
variable {V:Set (Point n)}{w:WeightedContact V}{ε:ℝ}{U:Set (ℂ×Vec 2)}{O:Set (Vec 3)}{H:Rows b n}{L:ℕ}{c a:Fin b→Fin p}
variable {F:Fin k→MvPolynomial (Vars p 3 n b) ℂ}{G:MvPolynomial (Vars p 3 n b) ℂ}
variable {I:Type}[Countable I]{t:ℂ}{y:Vec 2}{q:Vec p}{χ:I→ℂ→Vec 3}{Ω parts:I→Set ℂ}

theorem ScaleParts.restrict (A:ScaleParts (ε:=ε) (U:=U) (O:=O) (w:=w) (H:=H) (L:=L) (c:=c) (a:=a) (F:=F) t y q χ Ω parts)
    (N:I→Set ℂ)(op:∀i,IsOpen (N i)):
    ScaleParts (ε:=ε) (U:=U) (O:=O) (w:=w) (H:=H) (L:=L) (c:=c) (a:=a) (F:=F)
      t y q χ (fun i=>Ω i∩N i) (fun i=>parts i∩N i):=by
  refine ⟨A.nz,A.small,A.atBase,A.param,?_,fun i z hz=>A.guards i z hz.1⟩
  refine ⟨fun i=>(A.charts.op i).inter (op i),fun i=>(A.charts.mes i).inter (op i).measurableSet,
    fun i z hz=>⟨A.charts.sub i hz.1,hz.2⟩,fun i=>(A.charts.inj i).mono inter_subset_left,?_,fun i z hz=>A.charts.sheet i z hz.1⟩
  intro i j ij;exact (A.charts.dis ij).mono (Set.image_mono inter_subset_left) (Set.image_mono inter_subset_left)

/-- The genuine Poincaré--Lelong flux over the entire original chart bank,
including its zeros and both logarithm cuts, is O(r times cutoff derivative).
No choice of a single branch of argument over the curve is needed. -/
theorem physical_darg (B:Bool→Axes 3→ℕ)
    (est:∀h:Bool,∀e:Axes 3,LocalAreaBudget w ε U O H L c a F G (anglePair e.1 (axisPhase e.2) (rotor h)) (B h e))
    (A:ScaleParts (ε:=ε) (U:=U) (O:=O) (w:=w) (H:=H) (L:=L) (c:=c) (a:=a) (F:=F) t y q χ Ω parts)
    (g:I→ℂ→ℂ)(gEq:∀i z,g i z=value (jointPhysical w) H c a q (χ i z) G)
    (ca:∀i,AnalyticOnNhd ℂ (χ i) (Ω i))(ga:∀i,AnalyticOnNhd ℂ (g i) (Ω i))
    (f:Vec 3→ℝ)(fd:∀i,∀z∈parts i,DifferentiableAt ℝ f (χ i z))(K:ℝ)(Kp:0≤K)
    (fb:∀i,∀z∈parts i,‖fderiv ℝ f (χ i z)‖≤K)(z₀:Vec 3)(r:ℝ)
    (inB:∀i,∀z∈parts i,‖χ i z-z₀‖≤r):
    (∑'i,∫⁻z in parts i,ENNReal.ofReal |Divisor16.testFlux (f∘χ i) (g i) z|)≤
      ENNReal.ofReal K*((∑e:Axes 3,(B false e:ℝ≥0∞))+(∑e:Axes 3,(B true e:ℝ≥0∞)))*(ENNReal.ofReal (2*r)*ENNReal.ofReal (2*Real.pi)):=by
  classical
  let N:=fun (h:Bool)(i:I)=>Ω i∩(fun z=>rotor h*g i z) ⁻¹' Complex.slitPlane
  have op(h i):IsOpen (N h i):=(continuousOn_const.mul (ga i).continuousOn).isOpen_inter_preimage (A.charts.op i) Complex.isOpen_slitPlane
  let s:=fun h i=>parts i∩N h i
  let J:=fun i z=>ENNReal.ofReal |Divisor16.testFlux (f∘χ i) (g i) z|
  have each(h:Bool):(∑'i,∫⁻z in s h i,J i z)≤ENNReal.ofReal K*(∑e:Axes 3,(B h e:ℝ≥0∞))*(ENNReal.ofReal (2*r)*ENNReal.ofReal (2*Real.pi)):=by
    apply physical_arg_bound (rotor h) (B h) (est h) (A.restrict _ (op h)) g gEq (fun i=>(ca i).mono inter_subset_left) (fun i=>(ga i).mono inter_subset_left)
      (fun i z hz=>hz.2.2) f (fun i z hz=>fd i z hz.1) K Kp (fun i z hz=>fb i z hz.1) z₀ r (fun i z hz=>inB i z hz.1)
  have join(i):(∫⁻z in parts i,J i z)≤(∫⁻z in s false i,J i z)+(∫⁻z in s true i,J i z):=by
    let X:=s false i∪s true i
    have mx:MeasurableSet X:=((A.charts.mes i).inter (op false i).measurableSet).union ((A.charts.mes i).inter (op true i).measurableSet)
    have sub:X⊆parts i:=union_subset inter_subset_left inter_subset_left
    have zero:(∫⁻z in parts i\X,J i z)=0:=by
      calc _=∫⁻_ in parts i\X,(0:ℝ≥0∞):=by
             apply setLIntegral_congr_fun ((A.charts.mes i).diff mx);intro z hz
             have no:g i z=0:=by
               by_contra nk
               rcases Complex.mem_slitPlane_or_neg_mem_slitPlane nk with l|rr
               · exact hz.2 (.inl ⟨hz.1,A.charts.sub i hz.1,by simpa [rotor] using l⟩)
               · exact hz.2 (.inr ⟨hz.1,A.charts.sub i hz.1,by simpa [rotor] using rr⟩)
             simp [J,Divisor16.testFlux,logDeriv_apply,no]
           _=0:=by simp
    have eq:=lintegral_inter_add_sdiff (μ:=volume) (J i) (parts i) mx
    rw [zero,add_zero,inter_eq_right.mpr sub] at eq
    exact eq ▸ lintegral_union_le (J i) (s false i) (s true i)
  change (∑'i,∫⁻z in parts i,J i z)≤_
  apply (ENNReal.tsum_le_tsum join).trans
  rw [ENNReal.tsum_add]
  simpa only [mul_add,add_mul] using add_le_add (each false) (each true)
end EAC.ResultI.Weighted15
end
