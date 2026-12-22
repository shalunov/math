module
public import StrictFirstPeakMarks16
public import StrictFirstPhaseDrift16
public import StrictFirstLogZero16
public import StrictFirstFiniteClock16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Algebra Polynomial Matrix Metric Real
open scoped Classical NNReal
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](v:Fin 2→ℝ)(B:Rows k n)
def PeakDeficit (R:ℝ)(c:ℂ)(P:LaurentRing (Jfield V) k)(extra:Ring w):Prop:=
  ∃cut:Ring w,cut≠0 ∧∀ε>0,∃δ>0,∀m:ℕ,∀ᶠt:ℂ in 𝓝[≠] 0,∀z∈ball (center v) R,z 0=t→
    exp (-(m:ℝ)*depth t)≤‖atom w c z cut 0‖→
    ∃i∈P.coeff.support,let H:=(phase w c z B i 0).re
      (∀j∈P.coeff.support,(phase w c z B j 0).re≤H) ∧atom w c z extra 0≠0 ∧
      (min ‖physicalValue w c z B P 0‖ ‖clearedLine w c z B P 0‖≤exp (H-ε*lineScale w.a t)→
       ∃s∈closedBall (0:ℂ) (exp (-(δ*lineScale w.a t))),atom w c z extra s≠0 ∧
       physicalValue w c z B P s=0 ∧analyticOrderAt (physicalValue w c z B P) s≠⊤ ∧
       clearedLine w c z B P s=0 ∧analyticOrderAt (clearedLine w c z B P) s≠⊤)
theorem peak_deficit (sf:Surface V)(wb:w.onBase)(vi:imagCenter v∈w.O)(ord:∀i j,(B*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃R>0,∀c:ℂ,∀P:LaurentRing (Jfield V) k,LargeJet w c B P→∀extra:Ring w,extra≠0→PeakDeficit w v B R c P extra:=by
  classical
  obtain ⟨R,rp,col⟩:=first_collar w v vi B ord
  obtain ⟨O,on,oo,arc⟩:=physical_line_arc sf w wb v vi;obtain ⟨l,lp,inside⟩:=Metric.mem_nhds_iff.mp on
  refine ⟨min R l,lt_min rp lp,?_⟩;intro c P jet extra en
  obtain ⟨J,jp,h,g,hn,gn,m',marks,E,ep,hi⟩:=peak_floor w c B jet
  obtain ⟨J,rfl⟩:=Nat.exists_eq_succ_of_ne_zero jp.ne'
  obtain ⟨pol,hh,gg,ex,ms,forms⟩:=peak_marks w P h g extra marks
  obtain ⟨ρ,pp,hol,bd,rows⟩:=col c
  obtain ⟨cut,cn,go⟩:=finite_clock_disc w c pp _ bd (fun z hz nz ts s hs=>(hol z hz nz ts s (ball_subset_ball (by linarith) hs)).1) pol
  obtain ⟨K,kp,dr⟩:=phase_drift w c B pp _ (fun z hz nz ts s hs=>(hol z hz nz ts s hs).2) rows P.coeff.support
  refine ⟨cut,cn,?_⟩;intro ε eps;obtain ⟨δ,dp,root⟩:=first_log_zero w.pos J (ε/2) (by positivity)
  refine ⟨δ,dp,?_⟩;intro m;obtain ⟨T,tp,disk⟩:=go m
  let C:=K+T+1
  let m₀:ℝ:=P.coeff.support.card
  have mp:0≤m₀:=Nat.cast_nonneg _
  let A:=1+C+E*T+m₀+2*T
  obtain ⟨top,_,large⟩:=time_separation w.pos ((C+1)/δ)
  have budget:=(time_separation w.pos (2*m₀*T/ε)).2.2
  have tail:=(root A).and (top.eventually (eventually_ge_atTop (max 1 (1/T))))
  filter_upwards [large,budget,tail,top.eventually dr,top.eventually disk] with t lg bg tail drift disk
  intro z hz e paid;have nz:z 0≠0:=e ▸ lg.1;have ss:‖z 0‖≤1:=e ▸ lg.2.1
  let L:=depth t;let D:=lineScale w.a t
  have posD:0<D:=inv_pos.mpr (pow_pos (norm_pos_iff.mpr lg.1) _)
  have one:1≤L:=(le_max_left ..).trans tail.2
  have live:1≤T*L:=by rw [mul_comm];exact (div_le_iff₀ tp).mp ((le_max_right ..).trans tail.2)
  have reach:=ball_subset_ball (min_le_left R l) hz
  have j:=arc z (inside (ball_subset_ball (min_le_right R l) hz)) nz c
  have zz:lineLog z=L:=by unfold lineLog L depth;rw [e]
  obtain ⟨r,rpos,rad,tw,floor⟩:=disk z reach nz ss zz j paid
  let S:=exp (-(C*L));have sp:0<S:=exp_pos _
  have compare(b:ℝ)(le:b≤C):S≤exp (-b*L):=exp_le_exp.mpr (by dsimp [C] at le ⊢;nlinarith [mul_le_mul_of_nonneg_right le (zero_le_one.trans one)])
  have sr:S≤r:=(compare _ (by dsimp [C];linarith)).trans rad
  have sof:sphere (0:ℂ) S⊆closedBall 0 S:=sphere_subset_closedBall
  have incl:closedBall (0:ℂ) S⊆closedBall 0 (2*r):=closedBall_subset_closedBall (by linarith)
  have poly(s)(hs:s∈closedBall (0:ℂ) S):=floor s (incl hs)
  have safe(s)(hs:s∈closedBall (0:ℂ) S):CoeffSafe w c z P s (T*L):=forms (c:=c) (z:=z) (s:=s) (D:=T*L) (fun p hp=>by simpa only [neg_mul] using poly s hs p hp)
  have loc(s)(hs:s∈closedBall (0:ℂ) S):=hol z reach nz ss s ((closedBall_subset_ball (show S<4*ρ by linarith)) hs)
  have zero:(0:ℂ)∈closedBall (0:ℂ) S:=mem_closedBall_self sp.le
  have nzmark(s)(hs:s∈closedBall (0:ℂ) S)(p)(mem:p∈pol)(pn:p≠0):atom w c z p s≠0:=norm_ne_zero_iff.mp ((exp_pos _).trans_le ((poly s hs _ mem).2 pn)).ne'
  obtain ⟨a,pa,mx,jj,hj⟩:=hi (T*L) live z j (nzmark 0 zero h hh hn) (by simpa only [neg_mul] using (poly 0 zero g gg).2 gn)
    (fun i=>⟨(poly 0 zero _ (ms i).1).1,(poly 0 zero _ (ms i).2).1⟩)
  let H:=(phase w c z B a 0).re
  let f:=normalize H (physicalValue w c z B P)
  refine ⟨a,pa,mx,nzmark 0 zero extra ex en,?_⟩;intro small
  have eps':m₀*(T*L)≤(ε/2)*D:=by have hs:=mul_le_mul_of_nonneg_right bg.2.2 eps.le;rw [show 2*m₀*T/ε*depth t*ε=2*m₀*(T*L) by dsimp [L];field_simp] at hs;dsimp [D];linarith
  have sm:‖f 0‖≤exp (-((ε/2)*D)):=by
    rcases (min_le_iff.mp small) with p|p
    · dsimp only [f,normalize];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      apply (mul_le_mul_of_nonneg_left p (exp_pos _).le).trans;rw [←exp_add];apply exp_le_exp.mpr;dsimp [H,D];nlinarith [mul_pos eps posD]
    · apply (pay_denominator w c z B P 0 H (T*L) (ε*D) (safe 0 zero) p).trans;apply exp_le_exp.mpr;change -(ε*D)+m₀*(T*L)≤_;linarith
  have hu:AnalyticOnNhd ℂ f (closedBall 0 S):=fun s hs=>analyticAt_const.mul (safe_hol w c z s B P _ (loc s hs).1 (loc s hs).2 (safe s hs))
  have upper(s)(hs:s∈sphere (0:ℂ) S):‖f s‖≤exp (A*L):=by
    have mem:=sof hs;have ns:‖s‖≤S:=by simpa using mem
    have osc:=drift z reach nz ss zz s (ns.trans (compare K (by dsimp [C];linarith)))
    apply (envelope w c z B P s H (T*L) (safe s mem) (fun r hr=>(osc r hr).trans (add_le_add_left (mx r hr) 1))).trans
    have k:m₀≤exp (m₀*L):=EACJensen16.constant_cost m₀ L mp one
    apply (mul_le_mul_of_nonneg_right k (exp_pos _).le).trans;rw [←exp_add];apply exp_le_exp.mpr
    have h:0≤E*T:=mul_nonneg ep tp.le
    dsimp only [A,C];nlinarith [mul_nonneg h (zero_le_one.trans one),mul_nonneg kp.le (zero_le_one.trans one),mul_nonneg tp.le (zero_le_one.trans one)]
  have large' (b)(lb:b≤A):exp (-(A*L))≤exp (-(b*L)):=exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right lb (zero_le_one.trans one)))
  obtain ⟨s,hs,F0,Fi⟩:=tail.1 f ⟨S,sp.le⟩ (large' C (by dsimp [A];nlinarith [mul_nonneg ep tp.le])) hu sm upper
    ⟨jj,(large' (E*T) (by dsimp [A,C];linarith)).trans (by simpa only [mul_assoc] using hj)⟩
  have close:exp (-(δ*D))<S:=by
    have tmp:=mul_le_mul_of_nonneg_right lg.2.2 dp.le
    rw [show (C+1)/δ*depth t*δ=(C+1)*L by dsimp [L];field_simp] at tmp
    dsimp only [S];apply exp_lt_exp.mpr;change -(δ*D)<_;dsimp only [D];nlinarith
  have ins:s∈ball (0:ℂ) S:=closedBall_subset_ball close hs
  have a₀:(exp (-H):ℂ)≠0:=by exact_mod_cast (exp_pos _).ne'
  have v0:physicalValue w c z B P s=0:=(mul_eq_zero.mp F0).resolve_left a₀
  have ueq(x)(hx:x∈closedBall (0:ℂ) S):=unit_clear w c z B P x (fun i hi=>norm_ne_zero_iff.mp ((exp_pos _).trans_le ((safe x hx i hi).2.1)).ne')
  refine ⟨s,hs,nzmark s (ball_subset_closedBall ins) extra ex en,v0,?_,by rw [ueq _ (ball_subset_closedBall ins),v0,mul_zero],?_⟩
  · intro dead;apply Fi;apply analyticOrderAt_eq_top.mpr
    exact (analyticOrderAt_eq_top.mp dead).mono fun x hit=>by dsimp [f,normalize];rw [hit,mul_zero]
  · intro dead;apply Fi;apply analyticOrderAt_eq_top.mpr
    filter_upwards [analyticOrderAt_eq_top.mp dead,isOpen_ball.mem_nhds ins] with x hit hx
    rw [ueq _ (ball_subset_closedBall hx)] at hit
    have un:∏i∈P.coeff.support,atom w c z (Qread w (P.coeff i)).den x≠0:=Finset.prod_ne_zero_iff.mpr (fun i h=>norm_ne_zero_iff.mp ((exp_pos _).trans_le ((safe x (ball_subset_closedBall hx) i h).2.1)).ne')
    dsimp [f,normalize];rw [(mul_eq_zero.mp hit).resolve_left un,mul_zero]
end EAC.ResultI.Weighted15.Leaf16.First
end


