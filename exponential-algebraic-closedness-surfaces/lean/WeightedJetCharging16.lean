module
public import WeightedDominantJet16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

def jetPoly {J:ℕ}(p:Fin (J+1)→ℂ)(x:ℂ):ℂ:=∑i,p i*x^i.val

theorem near_chosen {J:ℕ}(p:Fin (J+1)→ℂ)(k:Fin (J+1))
    (r s L T A:ℝ)(rp:0<r)(sp:0<s)(sr:s≤r)(near:r≤4*s)
    (Tpos:0≤T)(Apos:0≤A)(Lpos:0≤L)
    (win:∀j,j≠k→jetMass p r j≤L*jetMass p r k)(big:A*r^J≤jetMass p r k)
    (loss:((J+1:ℕ):ℝ)*L*4^J≤1/4)(remainder:T*r*4^J≤A/4)
    (z:ℂ)(hz:‖z-c‖=s)(tail:‖f z-jetPoly p (z-c)‖≤T*r^(J+1)):
    ‖f z-p k*(z-c)^k.val‖≤‖p k*(z-c)^k.val‖/2:=by
  have bound k':jetMass p s k'≤jetMass p r k':=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le sr _) (norm_nonneg _)
  have grow:jetMass p r k≤4^J*jetMass p s k:=by
    have pw:r^k.val≤4^J*s^k.val:=by
      calc
        _≤(4*s)^k.val:=pow_le_pow_left₀ rp.le near _
        _=(4:ℝ)^k.val*s^k.val:=mul_pow .. 
        _≤_:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ k.isLt)) (pow_nonneg sp.le _)
    unfold jetMass;calc
      _≤‖p k‖*(4^J*s^k.val):=mul_le_mul_of_nonneg_left pw (norm_nonneg _)
      _=_:=by ring
  let B:=Finset.univ.erase k
  have pol:jetPoly p (z-c)-p k*(z-c)^k.val=∑j∈B,p j*(z-c)^j.val:=by
    have e:=Finset.sum_erase_add Finset.univ (fun j:Fin (J+1)=>p j*(z-c)^j.val) (Finset.mem_univ k)
    unfold jetPoly;dsimp [B];linear_combination -e
  have loss1:‖jetPoly p (z-c)-p k*(z-c)^k.val‖≤((J+1:ℕ):ℝ)*L*jetMass p r k:=by
    rw [pol];calc
      _≤∑j∈B,‖p j*(z-c)^j.val‖:=norm_sum_le _ _
      _≤∑_j∈B,L*jetMass p r k:=by
        apply Finset.sum_le_sum;intro j h;rw [norm_mul,norm_pow,hz]
        exact (bound j).trans (win j (Finset.mem_erase.mp h).1)
      _≤_:=by
        have sz:(B.card:ℝ)≤(J+1:ℕ):=by exact_mod_cast (by simpa using B.card_le_univ : B.card≤J+1)
        simp only [Finset.sum_const,nsmul_eq_mul];rw [mul_assoc]
        apply mul_le_mul_of_nonneg_right sz;unfold jetMass;positivity
  have q1:‖jetPoly p (z-c)-p k*(z-c)^k.val‖≤(1/4)*jetMass p s k:=by
    apply loss1.trans
    calc
      _≤((J+1:ℕ):ℝ)*L*(4^J*jetMass p s k):=mul_le_mul_of_nonneg_left grow (by positivity)
      _≤_:=by rw [←mul_assoc];apply mul_le_mul_of_nonneg_right loss;unfold jetMass;positivity
  have q2:‖f z-jetPoly p (z-c)‖≤(1/4)*jetMass p s k:=by
    apply tail.trans
    have h:=mul_le_mul_of_nonneg_right remainder (pow_nonneg rp.le J)
    have h2:=big.trans grow
    have pos4:0<(4:ℝ)^J:=by positivity
    rw [pow_succ];apply le_of_mul_le_mul_right (a:=(4:ℝ)^J) _ pos4
    nlinarith only [h,h2]
  have h:=dist_triangle (f z) (jetPoly p (z-c)) (p k*(z-c)^k.val)
  simp only [dist_eq_norm] at h
  rw [norm_mul,norm_pow,hz];change _≤jetMass p s k/2;linarith

theorem charge_jet {J N:ℕ}(p:Fin (J+1)→ℂ){D:ℝ}(hd:0<D)(a B T:ℝ)(ha:0≤a)(tp:0≤T)
    (high:∃j,exp (-B*D)≤‖p j‖)
    (low:∀j:Fin (J+1),j.val<N→‖p j‖<exp (-(B+(J:ℝ)*(a+1))*D))
    (loss:((J+1:ℕ):ℝ)*exp (-gap J*D)*4^J≤1/4)
    (tiny:T*exp (-a*D)*4^J≤exp (-B*D)/4)
    (an:AnalyticOnNhd ℂ f (closedBall c (exp (-a*D))))
    (tail:∀z∈closedBall c (exp (-a*D)),‖f z-jetPoly p (z-c)‖≤T*‖z-c‖^(J+1)):
    ∃e∈Icc a (a+1),(N:ℤ)≤∑ᶠ u,divisor f (closedBall c (exp (-e*D))) u:=by
  obtain ⟨e,he,k,nk,ne,big,_,win⟩:=visible_jet J N p hd a B ha high low
  let t:=exp (-e*D)
  have pt:0<t:=exp_pos _
  have bound:t≤exp (-a*D):=Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right he.1 hd.le])
  have c1:T*t*4^J≤exp (-B*D)/4:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound tp) (by positivity)).trans tiny
  have prox (s:ℝ)(sp:0<s)(sr:s≤t)(st:t≤4*s)(z:ℂ)(hz:z∈sphere c s):
      ‖f z-p k*(z-c)^k.val‖≤‖p k*(z-c)^k.val‖/2:=by
    have hs:=mem_sphere_iff_norm.mp hz
    have h:=tail z (closedBall_subset_closedBall (sr.trans bound) (sphere_subset_closedBall hz))
    rw [hs] at h;apply near_chosen p k t s _ T _ pt sp sr st tp (exp_pos _).le (exp_pos _).le win big loss c1 z hs
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le sr _) tp)
  refine ⟨e,he,(show (N:ℤ)≤k.val by exact_mod_cast nk).trans ?_⟩
  apply monomial_charge (r:=t/4) (R:=t) (by positivity) (by linarith) (an.mono (closedBall_subset_closedBall bound)) (p k) ne k.val
  · exact prox t pt le_rfl (by linarith)
  · exact prox _ (by positivity) (by linarith) (by linarith)
end EACJensen16
end
