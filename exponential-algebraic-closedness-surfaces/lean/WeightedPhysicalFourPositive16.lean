module
public import WeightedSimpleProjectionLimit16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Block16 Leaf16 Leaf16.First EACJensen16.OldGrowth EACJensen16.Raw16
variable {n k:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem four_positive (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(e:Fin k↪Fin n)(wt:∀i,scaleWeights w (e i)=w.a)
    (A:Rows k n)(eqA:selectRows e*w.U=A)(ai:Indep A)(ord:RowBudget w A w.a)
    (sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(pr:Prime F)
    (kernel:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)(ne:L.eqn.coeff.support.Nonempty):
    let f:=vectorRead (fixedMark w A (rawSlow A L.eqn));let H:=fun p:Plane=>newtonMax L.eqn.coeff.support ne (selectedSignal w e 0 (pairVec p))
    ∃c:ℂ,∃r>0,∀s>0,s≤r→
    let U:=ball (planeCenter v) (5*(3*s))
    ContinuousOn H U ∧∀B:(Y:ℝ)→PatchBank (f Y) (regularCurve (f Y) U),∀j:Fin 4,
      ∀χ:Plane→ℝ,ContDiff ℝ 2 χ→HasCompactSupport χ→(∀p,0≤χ p)→tsupport χ⊆closedBall (planeCenter v) (3*s)→WeakRead B (fun Y=>Y^w.a) H (steps c j) χ:=by
  intro f H
  obtain ⟨rf,pf,bf,cf,weak⟩:=printed_measure hq sf w wb v vi code e wt A eqA ai ord L.eqn ne
  obtain ⟨bg,cg,price⟩:=printed_counted hq sf w wb v vi code A ai ord L pr kernel
  obtain ⟨c,c0,c1,c2,c3⟩:=four_good (cf.union cg)
  have good(j:Fin 4):steps c j∉bf∪bg:=by fin_cases j;exact c0;exact c1;exact c2;exact c3
  choose rs prs pg using fun j=>price (steps c j) (fun m=>good j (Or.inr m))
  let rstar:=Finset.univ.inf' (by simp : (Finset.univ:Finset (Fin 4)).Nonempty) rs
  have rpos:0<rstar:=(Finset.lt_inf'_iff _).2 (fun j _=>prs j)
  obtain ⟨M,mp,r₀,p₀,smpl⟩:=physical_simple hq sf st w wb A ai sat kp kn lo hi L pr kernel ord v vi
  obtain ⟨r₁,p₁,active⟩:=physical_slow_active hq sf w wb v vi A ai
  obtain ⟨r₂,p₂,near⟩:=source_collar w v vi
  obtain ⟨r₃,p₃,base⟩:=Metric.mem_nhds_iff.mp (w.openO.mem_nhds vi)
  let radius:=min (min rf rstar) (min r₀ (min r₁ (min r₂ r₃)))
  have dp:0<radius:=lt_min (lt_min pf rpos) (lt_min p₀ (lt_min p₁ (lt_min p₂ p₃)))
  refine ⟨c,radius/16,by positivity,?_⟩;intro s sp sr U
  have big:5*(3*s)≤radius:=by linarith
  have small:9*s≤radius:=by linarith
  have big':5*(3*s)≤min r₀ (min r₁ (min r₂ r₃)):=big.trans (min_le_right ..)
  simp only [le_min_iff] at big'
  have loc(p)(pm:p∈U):pairVec p∈w.O:=base ((pairVec_center v ▸ pairVec_dist p (planeCenter v)).trans_lt (ball_subset_ball big'.2.2.2 pm))
  constructor
  · intro p pm;apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun p:Plane=>newtonMax L.eqn.coeff.support ne (fun i=>w.s (0,pairVec p) (e i))) p
    have cg:ContinuousAt (fun p:Plane=>fun i=>w.s (0,pairVec p) (e i)) p:=by
      apply continuousAt_pi.mpr;intro i
      have q0:ContinuousAt (fun p:Plane=>((0:ℂ),pairVec p)) p:=continuousAt_const.prodMk (pairVec_analytic p).continuousAt
      exact (continuous_apply (e i)).continuousAt.comp (((w.hol _ (loc p pm)).continuousAt).comp_of_eq q0 rfl)
    exact (newtonMax_cont L.eqn.coeff.support ne).continuousAt.comp cg
  intro B j χ sc hc nn su
  let E:=fun (Y:ℝ)=>{p:Plane|vectorRead (fixedMark w A M) Y p=0}
  let W:=closedBall (planeCenter v) (3*s)
  have cap:9*s≤rs j:=small.trans ((min_le_left ..).trans ((min_le_right ..).trans (Finset.inf'_le _ (Finset.mem_univ j))))
  have paid:=(pg j (9*s) (by positivity) cap).2 M mp
  rw [show 9*s/3=3*s from by ring] at paid
  obtain ⟨fn,cv⟩:=weak _ (fun m=>good j (Or.inl m)) (3*s) (by positivity) (by have h:9*s≤rf:=small.trans ((min_le_left ..).trans (min_le_left ..));linarith) χ sc hc nn su
  refine reduced_limit isOpen_ball E B (fun Y=>Y^w.a) H (steps c j) χ sc hc nn (su.trans (closedBall_subset_ball (by linarith:3*s<5*(3*s)))) su ?_ fn cv ?_
  · filter_upwards [near,active,smpl,eventually_gt_atTop (0:ℝ)] with Y an ac rank yp
    refine ⟨pow_pos yp _,fun p pm=>(source_holomorphic (q:=q) (b:=0) w Y p an.1 (an.2 _ (ball_subset_ball big'.2.2.1 pm))).1 A (rawSlow A L.eqn),
      fun p pm=>ac p (ball_subset_ball big'.2.1 pm) L.eqn (nonzero_generator L pr.ne_zero),?_⟩
    intro p pm root nonzero;exact fun z=>nonzero (rank p (ball_subset_ball big'.1 pm) root z)
  · intro u up;obtain ⟨γ,rate⟩:=paid u up
    filter_upwards [rate] with Y rate
    exact (pencilMass_mono (steps c j) (f Y) (S:=W∩E Y) (T:=W∩{p|‖vectorRead (fixedMark w A M) Y p‖≤exp (-(γ*Y^w.a))}) (fun p a=>⟨a.1,by change ‖vectorRead (fixedMark w A M) Y p‖≤_;rw [show vectorRead (fixedMark w A M) Y p=0 from a.2,norm_zero];exact (exp_pos _).le⟩)).trans rate
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
