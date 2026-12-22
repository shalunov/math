module
public import WeightedCoeffDomination15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem mixed_domination {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→Normal14.BP n) (f:Vec n→ℂ) (h:Vec n→ℝ)
    (fc:Continuous f) (fh:HasCompactSupport f) (hc:Continuous h) (hh:HasCompactSupport h) (bd:∀x,‖f x‖≤h x)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ):
    ‖leviAction S π p q f (wall A ε) (wall B δ)‖≤
      (leviAction S π p p (fun x=>(h x:ℂ)) (wall A ε) (wall B δ)).re+
      (leviAction S π q q (fun x=>(h x:ℂ)) (wall A ε) (wall B δ)).re:=by
  let P:=fun (b:Fin r→Normal14.BP n) (s:J×J×I×I)=>mixedBank A B b s.2.2.1 s.2.2.2 s.1 s.2.1
  let w:=fun (s:J×J×I×I) x=>pairWeight (imaginary A) ε x s.2.2.1 s.2.2.2*pairWeight (imaginary B) δ x s.1 s.2.1/16
  have wn (s x):0≤w s x:=div_nonneg (mul_nonneg (pairWeight_nonneg _ ep ..) (pairWeight_nonneg _ dp ..)) (by norm_num)
  have wc (s):Continuous (w s):=(((Complex.continuous_re.comp (pairWeight_smooth A ε _ _).continuous).mul (Complex.continuous_re.comp (pairWeight_smooth B δ _ _).continuous)).div_const 16)
  let C:=fun (p q:Fin r→Normal14.BP n) (t:Vec n→ℂ) (s:J×J×I×I)=>cycleCoeff S π (P p s) (P q s) (fun x=>t x*(w s x:ℂ))
  have eq (p q:Fin r→Normal14.BP n) (t:Vec n→ℂ) (tc:Continuous t) (th:HasCompactSupport t):
      leviAction S π p q t (wall A ε) (wall B δ)=∑s,C p q t s:=by
    rw [mixed_action S pr up π p q t tc th A B ep dp];simp only [C,P,w,Fintype.sum_prod_type,mixedWeight,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  let H:=fun x=>(h x:ℂ)
  have Hc:Continuous H:=Complex.continuous_ofReal.comp hc
  have Hh:HasCompactSupport H:=hh.comp_left (by simp : (0:ℝ)=(0:ℂ))
  rw [eq _ _ _ fc fh,eq _ _ _ Hc Hh,eq _ _ _ Hc Hh,Complex.re_sum,Complex.re_sum,←Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans;apply Finset.sum_le_sum;intro s _
  let h':=fun x=>h x*w s x
  have b (x):‖f x*(w s x:ℂ)‖≤h' x:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wn _ _)];exact mul_le_mul_of_nonneg_right (bd _) (wn _ _)
  have z:=cycleCoeff_cmp pr up π (P p s) (P q s) (fun x=>f x*(w s x:ℂ)) h'
    (fc.mul (Complex.continuous_ofReal.comp (wc s))) fh.mul_right (hc.mul (wc s)) hh.mul_right b
  simpa only [h',Complex.ofReal_mul,C,H] using z
end EAC.ResultI.Weighted15.Fan
end
