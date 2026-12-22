module
public import WeightedEdgeTests15
public import WeightedActualOffWall15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate ContDiff CompactlySupported
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Actual displaced time-diagonal energy is positive away from both
the vertex and real time, for every moving velocity exposing the selected
edge at the previously chosen support point. No positivity of a residual
measure, sharp rate, convergence of fixed-fan density or inverse sheet
through the point is assumed. -/
theorem positive_moving_energy {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (f:Vec n→ℂ) (fs:Smooth f) (fk:HasCompactSupport f)
    (hn:wallCurrent S (fun x k=>eval x (P k)) emptyRows emptyRows f (binary (A i-A j)) B≠0):
    ∃x₀:Vec n,((A i-A j) x₀).im≠0 ∧ ∀a:I→ℝ,a i≠a j→FaceAt A a i j x₀→
     ∃F:Vec (n+1)→ℝ,ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀y,0≤F y) ∧
       (∀y∈tsupport F,tailVec y≠0 ∧ (y 0).im≠0) ∧
       0<(wallCurrent (cylinder S) (cylProjection (fun x k=>eval x (P k))) (fun _:Fin 1=>X 0) (fun _=>X 0)
           (fun y=>(F y:ℂ)) (displace A a) (displace B 0)).re:=by
  let π:=fun (x:Vec n) k=>eval x (P k)
  obtain ⟨⟨bank⟩,sc,cc⟩:=cylinder_cycle_data pr up P dom
  obtain ⟨U,late⟩:=exists_ultrafilter_le (atTop:Filter ℕ)
  obtain ⟨q,qp,ν,_,fin,lim,_,_,x₀,hx,no⟩:=frozen_off_wall_point pr up sc bank fs fk (A i-A j) B hn U late
  letI : IsFiniteMeasureOnCompacts ν:=fin
  refine ⟨x₀,no,?_⟩
  intro a moving face
  have nx:x₀≠0:=by intro h;simpa [h] using no
  have nt:tieTime A a i j x₀≠0:=div_ne_zero (neg_ne_zero.mpr (by simpa [ContinuousLinearMap.sub_apply,Complex.sub_im] using no)) (sub_ne_zero.mpr moving)
  obtain ⟨c,cp,η,np,g,gs,gk,gn,pos,F,Fs,Fk,Fn,Foff,box⟩:=strip_tests ν hx A a i j moving nx nt face
  refine ⟨F,Fs,Fk,Fn,Foff,?_⟩
  let D:=q*(Real.exp (-c)/(Fintype.card I:ℝ))^2
  have dd:0<D:=by dsimp [D];positivity
  let G:C_c(Vec n,ℝ):=⟨⟨g,gs.continuous⟩,gk⟩
  let σ:=cylProjection π;let p:=fun _:Fin 1=>(X 0:Normal14.BP (n+1))
  let H:=fun y=>(F y:ℂ)
  let mA:=displace A a;let mB:=displace B (0:J→ℝ)
  let W:=wallCurrent (cylinder S) σ p p H mA mB
  have cl:=wall_current_limit (cylinder S) (cylinder_prime pr) (cylinder_dim_upper up) σ cc p p H
    (Complex.ofRealCLM.contDiff.comp Fs) (Fk.comp_left (by simp : ((0:ℝ):ℂ)=0)) mA mB width width width_pos width_pos width_lim width_lim
  have left:Tendsto (fun m=>D*(∫z,g z ∂bank.graphMeasure (chartMixed (binary (A i-A j)) B q (width m)))) U (𝓝 (D*∫z,g z ∂ν)):=(lim G).const_mul D
  have right:Tendsto (fun m=>16*(leviAction (cylinder S) σ p p H (wall mA (width m)) (wall mB (width m))).re) U (𝓝 (16*W.re)):=
    ((Complex.continuous_re.continuousAt.tendsto.comp (cl.mono_left late)).const_mul 16)
  have endb:D*(∫z,g z ∂ν)≤16*W.re:=by
    apply le_of_tendsto_of_tendsto left right
    filter_upwards [late (width_lim.eventually (gt_mem_nhds np))] with m sm
    apply branch_to_action pr up π bank A a B (A i-A j) qp (width_pos m) (width_pos m) F Fs.continuous Fk Fn g gs.continuous gk gn dd.le
    intro x u v
    by_cases gx:g x=0
    · simp only [gx,mul_zero,zero_mul];exact integral_nonneg (fun t=>mul_nonneg (Fn _) (mixed_nonneg _ _ (width_pos m) (width_pos m) ..))
    have strip:=box x gx _ (width_pos m) sm.le
    have integ:Integrable (fun t=>F (timePair t x)*tValue A a B 0 (width m) (width m) x u v t) volume:=by
      have hs:HasCompactSupport (fun t=>F (timePair t x)):=HasCompactSupport.of_support_subset_isCompact (Fk.image (continuous_apply 0)) (fun t ht=>⟨timePair t x,subset_tsupport F ht,rfl⟩)
      exact ((Fs.continuous.comp (timePair_arg x)).mul (tValue_cont A a B 0 (width_pos m) (width_pos m) x u v)).integrable_of_hasCompactSupport hs.mul_right
    exact time_gain A a B qp (width_pos m) (width_pos m) x u v i j c _ (fun t=>F (timePair t x)) (fun t=>Fn _) (g x) (gn x) (fun t ht=>(strip t ht).1) (fun t ht=>(strip t ht).2) integ
  have lt:0<16*W.re:=(mul_pos dd pos).trans_le endb
  change 0<W.re;linarith
end EAC.ResultI.Weighted15.Fan
end
