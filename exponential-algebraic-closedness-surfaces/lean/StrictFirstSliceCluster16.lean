module
public import StrictFirstPhysicalPacket16
public import StrictFirstSliceCost16
public import WeightedAnalyticCluster16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Matrix Metric Real MeromorphicOn
open scoped Classical NNReal ENNReal
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k N:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(B:Rows k n)
theorem slice_cluster {G H P:LaurentRing (Jfield V) k}
    (bank:PhysicalColumns w c B G H P (N+1))(floor:LargeJet w c B P):
    ∃off:Row k,∃X C:Fin (N+1)→LaurentRing (Jfield V) k,∃h g:Ring w,h≠0 ∧g≠0 ∧∃m:ℕ,∃marks:Fin m→Ring w×Ring w,
    ∀S:ℝ,0≤S→∃a>0,∃Q>0,∀ᶠD:ℝ in atTop,∀(z:Vec 3)(r:ℝ≥0),Nonempty (PlaneArc w c z)→exp (-D)≤(r:ℝ)→
      atom w c z h 0≠0→exp (-D)≤‖atom w c z g 0‖→(∀i,‖atom w c z (marks i).1 0‖≤exp D ∧‖atom w c z (marks i).2 0‖≤exp D)→
      (∀s∈closedBall (0:ℂ) (2*r),(∀p,AnalyticAt ℂ (atom w c z p) s) ∧(∀t,AnalyticAt ℂ (phase w c z B t) s) ∧
        ‖phase w c z B off s‖≤S*D ∧GoodTerm w c B z P s S D ∧∀i,GoodTerm w c B z (X i) s S D)→
      (∀i,GoodTerm w c B z (C i) 0 S D)→physicalValue w c z B G 0=0→‖physicalValue w c z B H 0‖≤exp (-Q*D)→
      ∃e∈Icc a (a+1),((N+1:ℕ):ℤ)≤∑ᶠs,divisor (physicalValue w c z B P) (closedBall 0 (exp (-e*D))) s:=by
  classical
  obtain ⟨off,X,C,h,hn,cols⟩:=physical_column_forms w c B bank
  obtain ⟨J,jp,h',g,hn',gn,m,marks,jet⟩:=physical_coefficient_floor w c B floor
  obtain ⟨J,rfl⟩:=Nat.exists_eq_succ_of_ne_zero jp.ne'
  refine ⟨off,X,C,h*h',g,mul_ne_zero hn hn',gn,m,marks,?_⟩;intro S sp
  obtain ⟨E,ep,low⟩:=jet S sp
  let K:=3+S
  have kp:0<K:=by dsimp [K];linarith
  obtain ⟨T,tp,der⟩:=OldArc.derivatives_cost K N
  let cost:=T+E+K
  obtain ⟨a,ap,Q,qp,cl⟩:=EACJensen16.analytic_cluster N J cost (by dsimp [cost];positivity)
  refine ⟨a,ap,Q+K,by positivity,?_⟩
  have xup:=Filter.eventually_all.mpr fun i:Fin (N+1)=>good_upper w c B (X i) S
  have cup:=Filter.eventually_all.mpr fun i:Fin (N+1)=>good_upper w c B (C i) S
  filter_upwards [cl,low,der,xup,cup,good_upper w c B P S,eventually_gt_atTop (0:ℝ)] with D cl low der xup cup pup dp
  intro z r arc rr cut gl mks local₀ cu gz small
  obtain ⟨j⟩:=arc
  have rd:=(j.read_all w c z (k:=k)).self_of_nhds
  rw [←rd.1,map_mul] at cut
  obtain ⟨wr,ctr⟩:=cols z ⟨j⟩ (by rw [←rd.1];exact left_ne_zero_of_mul cut)
  have jt:=low z ⟨j⟩ (by rw [←rd.1];exact right_ne_zero_of_mul cut) gl mks
  let U:=closedBall (0:ℂ) (2*r)
  have rp:=r.coe_nonneg
  have sub:closedBall (0:ℂ) (r:ℝ)⊆U:=closedBall_subset_closedBall (by linarith)
  have zr:(0:ℂ)∈U:=mem_closedBall_self (by linarith)
  have ax(i):AnalyticOnNhd ℂ (physicalValue w c z B (X i)) U:=fun s hs=>good_analytic w c B z (X i) s S D (local₀ s hs).1 (local₀ s hs).2.1 ((local₀ s hs).2.2.2.2 i)
  have wide(b:ℝ)(le:b≤cost):exp (b*D)≤exp (cost*D):=exp_le_exp.mpr (mul_le_mul_of_nonneg_right le dp.le)
  apply cl _ (fun s=>Complex.exp (phase w c z B off s)) _ r rr (fun i=>(ax i).mono sub)
    (fun s hs=>((local₀ s (sub hs)).2.1 off).cexp)
    (fun s hs=>good_analytic w c B z P s S D (local₀ s (sub hs)).1 (local₀ s (sub hs)).2.1 (local₀ s (sub hs)).2.2.2.1)
    wr _ _ _ _ _
  · intro i;rw [ctr gz i,norm_mul]
    calc _≤exp (K*D)*exp (-(Q+K)*D):=mul_le_mul (cup i z 0 (cu i)) small (norm_nonneg _) (exp_pos _).le
         _=_:=by rw [←exp_add];congr 1;ring
  · intro s hs i l
    exact (der _ r rr (ax i) (fun s hs=>xup i z s ((local₀ s hs).2.2.2.2 i)) l.succ s (sphere_subset_closedBall hs)).trans (wide T (by dsimp [cost];linarith))
  · intro s hs;rw [Complex.norm_exp]
    exact (exp_le_exp.mpr ((Complex.re_le_norm _).trans (local₀ s (sub (sphere_subset_closedBall hs))).2.2.1)).trans (wide S (by dsimp [cost,K];linarith))
  · intro s hs;exact (pup z s (local₀ s (sub (sphere_subset_closedBall hs))).2.2.2.1).trans (wide K (by dsimp [cost];linarith))
  · obtain ⟨i,hi⟩:=jt fun r hr=>(local₀ 0 zr).2.2.2.1 r hr |>.2.2
    refine ⟨i,le_trans ?_ hi.le⟩;apply exp_le_exp.mpr;dsimp [cost];nlinarith
end EAC.ResultI.Weighted15.Leaf16.First
end
