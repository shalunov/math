module
public import StrictFirstIntegratedMass16
public import StrictFirstPitchFit16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology Algebra Polynomial Matrix Metric Real MeromorphicOn MeasureTheory Function
open scoped Classical NNReal ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread Wronskian16 EACJensen16.OldGrowth Divisor16
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem all_inner_slices (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(A:Rows k n)(ai:Indep A)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(pr:Prime F)
    (ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G):
    letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
    ∃bad:Set ℂ,bad.Countable ∧∀c∉bad,∃R₀>0,∃cap:ℕ,∀M:Presentation n k,M.map (MvPolynomial.aeval (R:=ℂ) (oldSlot q A)).toRingHom≠0→
      ∃C d₀:ℕ,∀d≥d₀,∃N:ℕ,0<N ∧∃P:LaurentRing (Jfield V) k,P≠0 ∧
        (∀μ∈P.coeff.support,(∀i,μ i≤0) ∧(∑i,|μ i|)*(d+1:ℕ)≤C*N) ∧
        ∃h:Ring w,h≠0 ∧∃Q>0,∀R:ℝ,0<R→R≤R₀→∀m:ℕ,∀ᶠt:ℂ in 𝓝[≠] 0,∀u:ℂ,∀{g:ℕ}(x:Fin g→ℂ),Injective x→
          let f:=printedPlane w (noneRows n) A L.eqn t
          let p:=fun i=>pencilLift c u (x i)
          let μ:=fun i=>(analyticOrderAt (f∘pencilLift c u) (x i)).toNat
          (∀i,p i∈closedBall (planeCenter v) R ∧0<μ i ∧f (p i)=0 ∧
            exp (-(m:ℝ)*depth t)≤‖atom w c (vecClock (t,p i)) h 0‖ ∧ ‖ambientRead A M t (jointPhysical w (vecClock (t,p i)))‖≤exp (-Q*lineScale w.a t))→
          (N:ℝ≥0∞)*(∑i,(μ i:ℝ≥0∞))≤(cap:ℝ≥0∞)*fullRegionMass (pencilEq c u) (residualPlane w A P t) (closedBall (planeCenter v) (2*R)):=by
  classical
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨δ,dp,bad,ct,sol⟩:=first_cleared_charge hq sf w wb A ai ord v vi L pr ker
  refine ⟨bad,ct,?_⟩;intro c nc
  obtain ⟨ε,ep,U,un,op,O,onb,oo,cap,pack⟩:=pencil_pack w v vi code A L.eqn c
  obtain ⟨R₀,r₀p,ball'⟩:=static_collar v (inter_mem onb (ball_mem_nhds (Freeze15.center v) dp))
    (inter_mem un ((w.hol (imagCenter v) vi).eventually_analyticAt))
  refine ⟨R₀,r₀p,cap,?_⟩;intro M mn
  obtain ⟨C,d₀,sel⟩:=sol M mn c nc
  refine ⟨C,d₀,?_⟩;intro d hd
  obtain ⟨N,np,P,pn,wide,h,hn,a,ap,Q,qp,hit⟩:=sel d hd
  refine ⟨N,np,P,pn,wide,h,hn,Q,qp,?_⟩;intro R rp rle m
  let D:=1+‖c‖;have dd:0<D:=by dsimp [D];positivity
  let γ:=min ε R/D;have gp:0<γ:=div_pos (lt_min ep rp) dd
  have tick:=clock_fits (a:=w.a) (b:=w.b) w.pos a γ ap gp
  filter_upwards [hit m,tick,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (lt_min rp zero_lt_one))] with t hit tick nt small
  change t≠0 at nt
  have ts:‖t‖≤1:=(show ‖t‖<min R 1 by simpa using small).le.trans (min_le_right ..)
  have rad:‖t‖≤R:=(show ‖t‖<min R 1 by simpa using small).le.trans (min_le_left ..)
  intro u g x xi f p μ spec
  let Z:=residualPlane w A P t
  have get(p:Plane)(hp:p∈closedBall (planeCenter v) (2*R)):=ball' (rad.trans rle) p ((closedBall_subset_closedBall (by linarith)) hp)
  have inner(i):p i∈closedBall (planeCenter v) (2*R):=closedBall_subset_closedBall (by linarith) (spec i).1
  have win(i):∃e∈Icc a (a+1),(N:ℤ)≤∑ᶠs,divisor (Z∘pencilPoint c u (x i)) (closedBall 0 (exp (-e*lineScale w.a t))) s:=by
    let z:=vecClock (t,p i)
    have eq:=centered_read w c u (x i) t A P
    have ret:=hit z (get _ (inner i)).1.2 rfl (spec i).2.2.2.1 (spec i).2.2.1 (spec i).2.2.2.2
    simpa only [eq,Z,z,p] using ret
  choose e ei mass using win
  let r:=fun i=>exp (-e i*lineScale w.a t)
  have moved(i)(s:ℂ)(hs:s∈closedBall (0:ℂ) (r i)):
      pencilPoint c u (x i) s∈closedBall (planeCenter v) (2*R) ∧
      dist (pairVec (p i)) (pairVec (pencilPoint c u (x i) s))≤ε*‖t‖^w.b:=by
    have sb:‖s‖≤γ*‖t‖^w.b:=(show ‖s‖≤r i by simpa using hs).trans (tick _ (ei i).1)
    have dst:=pencil_dist c u (x i) s;change dist (p i) (pencilPoint c u (x i) s)≤D*‖s‖ at dst
    have short:dist (p i) (pencilPoint c u (x i) s)≤min ε R*‖t‖^w.b:=by
      apply dst.trans;calc D*‖s‖≤D*(γ*‖t‖^w.b):=mul_le_mul_of_nonneg_left sb dd.le
                           _=_:=by dsimp [γ];field_simp
    have wp:0≤‖t‖^w.b:=pow_nonneg (norm_nonneg _) _
    have sr:dist (p i) (pencilPoint c u (x i) s)≤R:=short.trans ((mul_le_mul_of_nonneg_right (min_le_right ..) wp).trans (mul_le_of_le_one_right rp.le (pow_le_one₀ (norm_nonneg _) ts)))
    refine ⟨mem_closedBall.mpr ?_,(pairVec_dist ..).trans (short.trans (mul_le_mul_of_nonneg_right (min_le_left ..) wp))⟩
    have src:=mem_closedBall.mp (spec i).1
    linarith [dist_triangle_left (pencilPoint c u (x i) s) (planeCenter v) (p i),dist_comm (pencilPoint c u (x i) s) (p i),dist_comm (planeCenter v) (p i)]
  apply pack t nt ts u x xi (fun i=>(get _ (inner i)).1.1) (fun i=>(get _ (inner i)).2.1)
    Z (closedBall (planeCenter v) (2*R)) (fun p hp=>(get p hp).2.1) N r (fun i=>(spec i).2.1) mass _ moved
  intro i s hs
  rw [←centered_read w c u (x i) t A P]
  apply cleared_hol w c _ s A P nt
  rw [pencil_move];exact (get _ (moved i s hs).1).2.2
theorem adjustable_first_bad_mass (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(A:Rows k n)(ai:Indep A)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(pr:Prime F)
    (ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G):
    letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
    ∃bad:Set ℂ,bad.Countable ∧∀c∉bad,∃R₀>0,∃cap:ℕ,∀M:Presentation n k,M.map (MvPolynomial.aeval (R:=ℂ) (oldSlot q A)).toRingHom≠0→
      ∃C d₀:ℕ,∀d≥d₀,∃N:ℕ,0<N ∧∃P:LaurentRing (Jfield V) k,P≠0 ∧
        (∀μ∈P.coeff.support,(∀i,μ i≤0) ∧(∑i,|μ i|)*(d+1:ℕ)≤C*N) ∧
        ∃h:Ring w,h≠0 ∧∃Q>0,∀R:ℝ,0<R→R≤R₀→∀m:ℕ,∀ᶠt:ℂ in 𝓝[≠] 0,∀ν:Measure ℂ,
          (N:ℝ≥0∞)*(∫⁻u,firstBadMass w A L.eqn M h v R Q c u t m ∂ν)≤
            (cap:ℝ≥0∞)*(∫⁻u,fullRegionMass (pencilEq c u) (residualPlane w A P t) (closedBall (planeCenter v) (2*R)) ∂ν):=by
  classical
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨bad,ct,bk⟩:=all_inner_slices hq sf w wb A ai ord v vi code L pr ker
  refine ⟨bad,ct,?_⟩;intro c nc;obtain ⟨R,rp,cap,proof⟩:=bk c nc
  refine ⟨R,rp,cap,?_⟩;intro M mn;obtain ⟨C,d₀,sel⟩:=proof M mn
  refine ⟨C,d₀,?_⟩;intro d hd;obtain ⟨N,np,P,pn,sz,h,hn,Q,qp,ev⟩:=sel d hd
  refine ⟨N,np,P,pn,sz,h,hn,Q,qp,?_⟩;intro s sp sle m
  filter_upwards [ev s sp sle m] with t charge;intro ν
  rw [←lintegral_const_mul' _ _ (by simp),←lintegral_const_mul' _ _ (by simp)];apply lintegral_mono;intro u
  apply total_from_finite;intro g x xi
  exact charge u _ (fun i j e=>xi (Subtype.ext e)) (fun i=>(x i).property)
end EAC.ResultI.Weighted15.Block16
end

