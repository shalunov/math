module
public import WeightedBadNetCost16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 BoundaryNet Block16
variable {n:ℕ}{V:Set (Point n)}
theorem pairVec_dist (x z:Plane):dist (pairVec x) (pairVec z)≤dist x z:=by
  rw [dist_pi_le_iff dist_nonneg];intro j;rw [Prod.dist_eq];fin_cases j
  · exact le_max_left .. 
  · exact le_max_right ..
theorem physical_depth_cost (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    ∃C K:ℝ≥0∞,C≠⊤∧K≠⊤ ∧∃O∈𝓝 (Freeze15.center v),IsOpen O ∧∀{b:ℕ}(H:Rows b n)(L:ℕ),
    (∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)→∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
    ∀(F G:MvPolynomial (RawVars 3 n b) ℂ),∃J:ℝ≥0∞,J≠⊤∧∀{t:ℂ},t≠0→‖t‖≤1→
    ∀(D S W:Set Plane),IsOpen D→TotallyBounded S→
    let f:=flatRead (jointPhysical w) H F t;let g:=flatRead (jointPhysical w) H G t
    AnalyticOnNhd ℂ f D→AnalyticOnNhd ℂ g D→(∀z∈D,f z=0→¬f=ᶠ[𝓝 z]0)→
    ∀B:PatchBank f (regularCurve f D),∀r ρ h:ℝ,(0<r) → (r≤ρ) → (8*ρ≤ε*‖t‖^L) → (0≤h) →
    (∀p∈S,f p=0∧‖g p‖≤h∧closedBall p ρ⊆D ∧closedBall p ρ⊆W ∧
      ∀x∈closedBall p (8*ρ),vecClock (t,x)∈O ∧(t,pairVec x)∈U)→
    ∀(μ:Measure Plane)(E:ℝ≥0∞),(∀p∈S,μ (S∩closedBall p (6*r))≤E*ENNReal.ofReal r)→
    μ S*(ENNReal.ofReal r*ballPay)≤E*(K*B.area (W∩depthRegion D g h)+(C*B.area W)*ENNReal.ofReal (r/ρ)*J):=by
  obtain ⟨C,fc,grid⟩:=physical_root_grid
  obtain ⟨K,fk,O,oh,oo,cov⟩:=fixed_depth_cover w v inside code
  refine ⟨C,K,fc,fk,O,oh,oo,?_⟩;intro b H L ord
  obtain ⟨ε,ep,U,un,uo,pair⟩:=cov H L ord
  refine ⟨ε,ep,U,un,uo,?_⟩;intro F G
  obtain ⟨k,d,net⟩:=pair F G
  refine ⟨ENNReal.ofReal ((k:ℝ)*(2+4*d)),ENNReal.ofReal_ne_top,?_⟩
  intro t tn ts D S W op tb f g af ag act B r ρ h rp small pitch hp fit μ E loc
  have Rp:=lt_of_lt_of_le rp small
  obtain ⟨T,Tmem,card,cover⟩:=grid op af act B ρ Rp tb (fun p m=>⟨(fit p m).2.2.1,(fit p m).1,(fit p m).2.2.2.1⟩)
  let y(j:T):=pairVec (planeHome.symm j.val)
  have guards(j:T)(x)(xm:x∈cubePart j.val (4*ρ)):=by
    have m:=Tmem j.val j.property
    have near:dist x (planeHome.symm j.val)≤8*ρ:=by
      have nn:=encoded_dist ((cube_exact (by positivity : 0<4*ρ)).mp xm);linarith
    exact And.intro ((fit _ m).2.2.2.2 x near).1 (And.intro ((fit _ m).2.2.2.2 x near).2 ((pairVec_dist ..).trans (near.trans pitch)))
  have yu(j:T):(t,y j)∈U:=((fit _ (Tmem _ j.property)).2.2.2.2 _ (mem_closedBall_self (by positivity))).2
  obtain ⟨far,edge,fs,js,cj,cf,all⟩:=net tn ts D S W op tb af ag act B r (4*ρ) h rp (by positivity) hp
    (fun p m=>⟨(closedBall_subset_closedBall small).trans (fit p m).2.2.1,(fit p m).1,(fit p m).2.1,(closedBall_subset_closedBall small).trans (fit p m).2.2.2.1⟩)
    T y yu guards (fun p m x xm=>cover p m x (closedBall_subset_closedBall small xm))
  exact bad_net_cost rp Rp small μ card cf cj all (fun p m=>loc p ((Finset.mem_union.mp m).elim (fun e=>fs e) (fun e=>js e)))
end EAC.ResultI.Weighted15.Divisor16
end
