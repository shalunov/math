module
public import WeightedCenteredCollar16
public import WeightedPeriodFilling16
public import WeightedPrimitivePeriod16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
abbrev physicalBank (F:ℂ × ℂ → ℂ)(c:ℂ)(R:ℝ)(b:ℂ)(h:ℝ):punctDisc b (Real.exp h)→Finset ℂ:=
  fun w=>rootBank F c R w.val
def ModelsLift {b:ℂ}{h:ℝ}{S:punctDisc b (Real.exp h)→Finset ℂ}(g:clockLifts b h S)(f:ℂ→ℂ):Prop:=
  ∀z∈rootDisc h (ramification g),z≠0→∀L:ℂ,Complex.exp L=z→f z=extended (readLift g) ((ramification g:ℂ)*L)
theorem normalized_injective {b:ℂ}{h:ℝ}{S:punctDisc b (Real.exp h)→Finset ℂ}
    (cover:IsCoveringMap (graphProj S))(g:clockLifts b h S){f:ℂ→ℂ}(model:ModelsLift g f):
    InjOn (fun z:ℂ=>(b+z^(ramification g),f z)) (rootDisc h (ramification g) \ {0}):=by
  let m:=ramification g
  have mp:0<m:=positive_ramification cover g
  intro x hx y hy eq
  have xn:x≠0:=hx.2;have yn:y≠0:=hy.2
  have p:x^m=y^m:=add_left_cancel (congrArg Prod.fst eq)
  have e:Complex.exp ((m:ℂ)*log x)=Complex.exp ((m:ℂ)*log y):=by simpa only [exp_nat_mul,exp_log xn,exp_log yn] using p
  obtain ⟨n,shifted⟩:=Complex.exp_eq_exp_iff_exists_int.mp e
  let X:half h:=⟨m*log x,log_mem_half mp hx.1 xn⟩
  let Y:half h:=⟨m*log y,log_mem_half mp hy.1 yn⟩
  have same:X=shiftInt h n Y:=Subtype.ext shifted
  have v: f x=f y:=congrArg Prod.snd eq
  rw [model x hx.1 xn _ (exp_log xn),model y hy.1 yn _ (exp_log yn)] at v
  change extended (readLift g) X.val=extended (readLift g) Y.val at v
  simp only [extended,dif_pos X.2,dif_pos Y.2] at v
  rw [same] at v
  obtain ⟨j,hj⟩:=(shift_stabilizer cover g Y n).mp v
  have eL:log x=log y+(j:ℂ)*turn:=by
    change (m:ℂ)*log x=(m:ℂ)*log y+(n:ℂ)*turn at shifted
    rw [hj,Int.cast_mul,Int.cast_natCast] at shifted
    apply mul_left_cancel₀ (show (m:ℂ)≠0 by exact_mod_cast mp.ne')
    convert shifted using 1 <;> ring
  simpa only [exp_log xn,exp_log yn] using Complex.exp_eq_exp_iff_exists_int.mpr ⟨j,eL⟩
/-- Bounded continuation on the actual cover, filled at the original central point,
with the smallest clock exponent. No repeated parameterization of a branch. -/
theorem fill_original_lift {F:ℂ × ℂ → ℂ}{c b:ℂ}{r R h:ℝ}{U:Set ℂ}(op:IsOpen U)
    (rp:0<r)(lt:r<R)(an:AnalyticOnNhd ℂ F (U ×ˢ closedBall c R))
    (gap:∀w∈U,∀z∈closedBall c R,z∉ball c r→F (w,z)≠0)
    (center:∀z∈closedBall c R,F (b,z)=0→z=c)(hb:b∈U)
    (sm:punctDisc b (Real.exp h)⊆U){N:ℕ}(card:∀w∈punctDisc b (Real.exp h),(rootBank F c R w).card=N)
    (cover:IsCoveringMap (graphProj (physicalBank F c R b h)))(g:clockLifts b h (physicalBank F c R b h)):
    ∃f:ℂ→ℂ,AnalyticOnNhd ℂ f (rootDisc h (ramification g)) ∧ ModelsLift g f ∧ f 0=c ∧
      (∀z∈rootDisc h (ramification g),f z∈closedBall c R ∧ F (b+z^(ramification g),f z)=0) ∧
      InjOn (fun z:ℂ=>(b+z^(ramification g),f z)) (rootDisc h (ramification g) \ {0}):=by
  let m:=ramification g;have mp:0<m:=positive_ramification cover g
  have exactR(z:half h):readLift g z∈closedBall c R ∧ F (b+Complex.exp z.val,readLift g z)=0:=
    (bank_exact rp lt an gap (sm (clockMap b h z).2) _).mp (readEquiv cover z g).2
  have lim:∀z∈half h,‖extended (readLift g) z‖≤R+‖c‖:=by
    intro z hz;rw [extended,dif_pos hz]
    exact norm_le_of_mem_closedBall (exactR ⟨z,hz⟩).1 |>.trans (by linarith)
  obtain ⟨f,af,model⟩:=fill_period mp (primitive_period cover g) (actual_lift_analytic op rp lt an gap sm card g) lim
  have off(z)(hz:z∈rootDisc h m)(zn:z≠0):f z∈closedBall c R ∧ F (b+z^m,f z)=0:=by
    let w:half h:=⟨m*log z,log_mem_half mp hz zn⟩
    have p:Complex.exp w.val=z^m:=by simp [w,exp_nat_mul,exp_log zn]
    have read:=model z hz zn _ (exp_log zn);change f z=extended (readLift g) w.val at read
    rw [extended,dif_pos w.2] at read
    rw [read,←p];exact exactR w
  have inside:(0:ℂ)∈rootDisc h m:=mem_ball_self (Real.exp_pos _)
  have near:rootDisc h m∈𝓝 (0:ℂ):=isOpen_ball.mem_nhds inside
  have ev:∀ᶠz in 𝓝[≠] (0:ℂ),f z∈closedBall c R ∧ F (b+z^m,f z)=0:=by
    filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with z hz zn;exact off z hz zn
  have f0:ContinuousAt f 0:=(af 0 inside).continuousAt
  have cb:f 0∈closedBall c R:=isClosed_closedBall.mem_of_tendsto (f0.tendsto.mono_left nhdsWithin_le_nhds) (ev.mono fun _ hz=>hz.1)
  have at0:ContinuousAt (fun z:ℂ=>F (b+z^m,f z)) 0:=by
    apply ContinuousAt.comp (f:=fun z:ℂ=>(b+z^m,f z))
    · simpa [zero_pow mp.ne'] using (an (b,f 0) ⟨hb,cb⟩).continuousAt
    · exact (continuousAt_const.add (continuousAt_id.pow _)).prodMk f0
  have zero:F (b,f 0)=0:=by
    have e: F (b+(0:ℂ)^m,f 0)∈({0}:Set ℂ):=isClosed_singleton.mem_of_tendsto (at0.tendsto.mono_left nhdsWithin_le_nhds) (ev.mono fun _ hz=>hz.2)
    simpa only [zero_pow mp.ne',add_zero,mem_singleton_iff] using e
  refine ⟨f,af,model,center _ cb zero,?_,normalized_injective cover g model⟩
  intro z hz;by_cases eq:z=0
  · subst z;change f 0∈closedBall c R ∧ F (b+(0:ℂ)^m,f 0)=0;simpa [zero_pow mp.ne'] using And.intro cb zero
  · exact off z hz eq
end EAC.ResultI.Weighted15.Divisor16
end
