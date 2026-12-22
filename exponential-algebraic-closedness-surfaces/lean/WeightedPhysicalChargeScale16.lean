module
public import WeightedWronskianCharge16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical NNReal ENNReal
namespace EACJensen16
open EAC.ResultI.Weighted15.Wronskian16
theorem eventual_absorb (K s t:ℝ)(h:s<t):
    ∀ᶠD:ℝ in atTop,K*exp (s*D)<exp (t*D):=by
  have lim:Tendsto (fun D:ℝ=>exp ((t-s)*D)) atTop atTop:=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr h))
  filter_upwards [lim.eventually_gt_atTop K] with D hd
  calc K*exp (s*D)<exp ((t-s)*D)*exp (s*D):=mul_lt_mul_of_pos_right hd (exp_pos _)
       _=_:=by rw [←exp_add];ring_nf

/-- Uniform small-exponential disk charge. Only one cost exponent for the physical
upper bounds and lower jet is used; no choice of auxiliary scales at each zero. -/
theorem wide_charge (N J:ℕ)(B:ℝ)(bp:0≤B):
    ∃a>1,∃Q>0,∀ᶠD:ℝ in atTop,∀(z:Fin (N+1)→ℂ→ℂ)(u:ℂ→ℂ)(r:ℝ≥0),
    exp (-D)≤(r:ℝ)→(∀i,AnalyticOnNhd ℂ (z i) (closedBall 0 r))→AnalyticOnNhd ℂ u (closedBall 0 r)→
    (∀i,‖z i 0‖≤exp (-Q*D))→
    (∀x∈sphere (0:ℂ) r,∀i:Fin (N+1),∀j:Fin N,‖iteratedDeriv j.val.succ (z i) x‖≤exp (B*D))→
    (∀x∈sphere (0:ℂ) r,‖u x‖≤exp (B*D))→(∀x∈sphere (0:ℂ) r,‖u x*actual z x‖≤exp (B*D))→
    (∃i:Fin (J+1),exp (-B*D)≤‖iteratedDeriv i.val (fun x=>u x*actual z x) 0/(i.val.factorial:ℂ)‖)→
    ∃e∈Icc a (a+1),((N+1:ℕ):ℤ)≤∑ᶠq,divisor (fun x=>u x*actual z x) (closedBall 0 (exp (-e*D))) q:=by
  let a:=2*B+J+4
  let Q:=B*(N+3)+J+J*(a+1)+4
  have ap:0<a:=by dsimp [a];positivity
  have qp:0<Q:=by dsimp [Q];positivity
  let K:ℝ:=Fintype.card (Equiv.Perm (Fin (N+1)))
  have k0:0≤K:=by dsimp [K];positivity
  refine ⟨a,by dsimp [a];linarith [Nat.cast_nonneg (α:=ℝ) J],Q,qp,?_⟩
  have h1:=eventual_absorb 2 (-a) (-1) (by dsimp [a];linarith [Nat.cast_nonneg (α:=ℝ) J])
  have h2:=eventual_absorb (4*((J+1:ℕ):ℝ)*4^J) (-gap J) 0 (by linarith [gap_pos J])
  have h3:=eventual_absorb (8*4^J) (B+(J+1)-a) (-B) (by dsimp [a];linarith)
  have h4:=eventual_absorb K (B-Q+B*N+J) (-(B+J*(a+1))) (by dsimp [Q];nlinarith)
  filter_upwards [h1,h2,h3,h4,eventually_gt_atTop (0:ℝ)] with D dh1 dh2 dh3 dh4 hd
  intro z u r rr az au small jets uu bd high
  have rp:0<(r:ℝ):=(exp_pos _).trans_le rr
  have ri:(r:ℝ)⁻¹≤exp D:=by
    rw [←inv_inv (exp D),inv_le_inv₀ rp (by positivity)];simpa only [←Real.exp_neg,neg_neg] using rr
  have riPow (i:ℕ):(r:ℝ)⁻¹^i≤exp ((i:ℝ)*D):=by rw [Real.exp_nat_mul];gcongr
  apply wronskian_charge z u r (by exact_mod_cast rp) az au (exp (-Q*D)) (exp (B*D)) (exp (B*D)) (exp (B*D))
    (exp_pos _).le (exp_pos _).le small jets uu bd hd a B ap.le _ _ _ _ high
  · simp only [neg_one_mul] at dh1;linarith
  · simp only [zero_mul,exp_zero] at dh2;linarith
  · calc 2*exp (B*D)*(r:ℝ)⁻¹^(J+1)*exp (-a*D)*4^J
          ≤2*exp (B*D)*exp (((J+1:ℕ):ℝ)*D)*exp (-a*D)*4^J:=by gcongr;exact riPow _
         _= (8*4^J)*exp ((B+(J+1)-a)*D)/4:=by
           push_cast;rw [show (B+(J+1)-a)*D=B*D+((J:ℝ)+1)*D+-a*D by ring,exp_add,exp_add];ring
         _≤_:=by linarith
  · intro j hj;have jle:(j.val:ℝ)≤J:=by exact_mod_cast Nat.le_of_lt_succ j.isLt
    calc (exp (B*D)*(K*exp (-Q*D)*exp (B*D)^N))*(r:ℝ)⁻¹^j.val
          ≤ (exp (B*D)*(K*exp (-Q*D)*exp (B*D)^N))*exp ((J:ℝ)*D):=by
            gcongr;exact (riPow j.val).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right jle hd.le))
         _= K*exp ((B-Q+B*N+J)*D):=by
           rw [←Real.exp_nat_mul,show (B-Q+B*N+J)*D=B*D+-Q*D+(N:ℝ)*(B*D)+(J:ℝ)*D by ring,exp_add,exp_add,exp_add];ring
         _<_:=dh4
theorem exponential_charge (N J:ℕ)(B:ℝ)(bp:0≤B):
    ∃a>0,∃Q>0,∀ᶠD:ℝ in atTop,∀(z:Fin (N+1)→ℂ→ℂ)(u:ℂ→ℂ)(r:ℝ≥0),
    exp (-D)≤(r:ℝ)→(∀i,AnalyticOnNhd ℂ (z i) (closedBall 0 r))→AnalyticOnNhd ℂ u (closedBall 0 r)→
    (∀i,‖z i 0‖≤exp (-Q*D))→
    (∀x∈sphere (0:ℂ) r,∀i:Fin (N+1),∀j:Fin N,‖iteratedDeriv j.val.succ (z i) x‖≤exp (B*D))→
    (∀x∈sphere (0:ℂ) r,‖u x‖≤exp (B*D))→(∀x∈sphere (0:ℂ) r,‖u x*actual z x‖≤exp (B*D))→
    (∃i:Fin (J+1),exp (-B*D)≤‖iteratedDeriv i.val (fun x=>u x*actual z x) 0/(i.val.factorial:ℂ)‖)→
    ∃e∈Icc a (a+1),((N+1:ℕ):ℤ)≤∑ᶠq,divisor (fun x=>u x*actual z x) (closedBall 0 (exp (-e*D))) q:=by
  obtain ⟨a,h,q,hq,ok⟩:=wide_charge N J B bp
  exact ⟨a,by linarith,q,hq,ok⟩
end EACJensen16
end
