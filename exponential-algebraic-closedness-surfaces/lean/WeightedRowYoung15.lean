module
public import WeightedLogFatou15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15
variable {X:Type*} [MeasurableSpace X]

private theorem weighted_young {u z j e d L:ℝ} (up:0≤u) (zp:0≤z) (jp:0≤j) (ep:0≤e) (dp:0≤d) (lp:0<L) (h:j^2≤e*d):
    2*u*z*j≤(u^2*e)/L+L*(z^2*d):=by
  let a:=u^2*e/L;let b:=L*(z^2*d)
  have ap:0≤a:=div_nonneg (mul_nonneg (sq_nonneg _) ep) lp.le
  have bp:0≤b:=mul_nonneg lp.le (mul_nonneg (sq_nonneg _) dp)
  have ub:(2*u*z*j)^2≤4*(a*b):=by
    have hb:=mul_le_mul_of_nonneg_left h (show 0≤4*u^2*z^2 by positivity)
    unfold a b;field_simp;linear_combination hb
  apply (sq_le_sq₀ (by positivity) (add_nonneg ap bp)).mp
  nlinarith [sq_nonneg (a-b)]

/-- Uniform absorption of the whole first-derivative term, from each
two-by-two positive minor. The constants only depend on the dimension. -/
theorem young_row_budget {n:ℕ} (μ:Measure X) (u E:X→ℝ) (z j D:Fin (n+1)→X→ℝ)
    (pos:∀i,∀ᵐ x ∂μ,0≤u x ∧ 0≤z i x ∧ 0≤j i x ∧ 0≤E x ∧ 0≤D i x ∧ (j i x)^2≤E x*D i x)
    (hA:Integrable (fun x=>(u x)^2*E x) μ) (hB:∀i,Integrable (fun x=>(z i x)^2*D i x) μ)
    (hC:∀i,Integrable (fun x=>2*u x*z i x*j i x) μ):
    2*(∑i,∫x,2*u x*z i x*j i x ∂μ)≤(1/2)*(∫x,(u x)^2*E x ∂μ)+
      (8*((n:ℝ)+1))*(∑i,∫x,(z i x)^2*D i x ∂μ):=by
  let d:ℝ:=(n:ℝ)+1;let L:=4*d
  have dp:0<d:=by dsimp [d];positivity
  have lp:0<L:=by dsimp [L];positivity
  let A:=∫x,(u x)^2*E x ∂μ
  let B:=fun i=>∫x,(z i x)^2*D i x ∂μ
  have est (i): (∫x,2*u x*z i x*j i x ∂μ)≤A/L+L*B i:=by
    have eq:A/L+L*B i=∫x,((u x)^2*E x)/L+L*((z i x)^2*D i x) ∂μ:=by
      rw [integral_add (hA.div_const _) ((hB i).const_mul _),integral_div,integral_const_mul]
    rw [eq];apply integral_mono_ae (hC i) ((hA.div_const _).add ((hB i).const_mul _))
    filter_upwards [pos i] with x hx
    exact weighted_young hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 lp hx.2.2.2.2.2
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>est i)
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one] at s
  change (∑i,∫x,2*u x*z i x*j i x ∂μ)≤d*(A/L)+L*∑i,B i at s
  have eq:d*(A/L)=A/4:=by dsimp [L];field_simp
  rw [eq] at s;change _≤ 1/2*A+8*d*(∑i,B i);dsimp only [L] at s;linarith
end EAC.ResultI.Weighted15
end
