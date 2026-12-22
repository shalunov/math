module
public import OrdinaryDominantFrame16
public import Mathlib.Analysis.Polynomial.MahlerMeasure
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {n:ℕ}
def bankPoly (y:Fin n→ℂ):ℂ[X]:=∏i,(X-C (y i))
def atRadius (p:ℂ[X]) (R:ℝ):ℂ[X]:=p.comp (C (R:ℂ)*X)
def height (p:ℂ[X]) (R:ℝ):ℝ:=(atRadius p R).supNorm
theorem height_coeff (p:ℂ[X]) (R:ℝ) (rp:0<R)(i:ℕ):‖p.coeff i‖*R^i≤height p R:=by
  simpa [height,atRadius,norm_mul,norm_pow,abs_of_pos rp] using (atRadius p R).le_supNorm i
theorem height_attained (p:ℂ[X]) (R:ℝ) (rp:0<R):∃i:ℕ,height p R=‖p.coeff i‖*R^i:=by
  simpa [height,atRadius,norm_mul,norm_pow,abs_of_pos rp] using (atRadius p R).exists_eq_supNorm
theorem computed_mahler (y:Fin n→ℂ) {R:ℝ}(rp:0<R):
    (atRadius (bankPoly y) R).mahlerMeasure=∏i,max R ‖y i‖:=by
  have e (i:Fin n):atRadius (X-C (y i)) R=C (R:ℂ)*X+C (-y i):=by simp [atRadius,sub_eq_add_neg]
  have scale (s:Finset (Fin n)):
      (atRadius (∏i∈s,(X-C (y i))) R).mahlerMeasure=∏i∈s,max R ‖y i‖:=by
    induction s using Finset.induction_on with
    | empty=>simp [atRadius]
    | @insert i s ni ih=>
      rw [Finset.prod_insert ni,Finset.prod_insert ni]
      unfold atRadius
      rw [mul_comp,mahlerMeasure_mul]
      change (atRadius (X-C (y i)) R).mahlerMeasure*(atRadius _ R).mahlerMeasure=_
      rw [ih,e,mahlerMeasure_C_mul_X_add_C (by exact_mod_cast rp.ne')]
      simp [abs_of_pos rp]
  exact scale Finset.univ

theorem degree_at_radius (y:Fin n→ℂ) {R:ℝ} (rp:0<R):(atRadius (bankPoly y) R).natDegree=n:=by
  have deg:(bankPoly y).natDegree=n:=by simp [bankPoly,natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C (y i))]
  have rne:(R:ℂ)≠0:=by exact_mod_cast rp.ne'
  simp [atRadius,natDegree_comp,natDegree_C_mul_X _ rne,deg]

theorem coeff_root_comparison (n:ℕ):∃K:ℝ,1≤K ∧ ∀y:Fin n→ℂ,∀R:ℝ,0<R→
    (∏i,max R ‖y i‖)≤K*height (bankPoly y) R ∧
    height (bankPoly y) R≤K*(∏i,max R ‖y i‖):=by
  let K:=max 1 (max (Real.sqrt ((n:ℝ)+1)) (n.choose (n/2):ℝ))
  have r:Real.sqrt ((n:ℝ)+1)≤K:=(le_max_left ..).trans (le_max_right ..)
  have c:(n.choose (n/2):ℝ)≤K:=(le_max_right ..).trans (le_max_right ..)
  refine ⟨K,le_max_left ..,fun y R rp=>?_⟩
  let p:=atRadius (bankPoly y) R
  have d:p.natDegree=n:=degree_at_radius y rp
  have a:=p.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
  have b:=p.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure
  rw [d] at a b
  change (∏i,max R ‖y i‖)≤K*p.supNorm ∧ p.supNorm≤K*(∏i,max R ‖y i‖)
  rw [←computed_mahler y rp]
  exact ⟨a.trans (mul_le_mul_of_nonneg_right r p.supNorm_nonneg),b.trans (mul_le_mul_of_nonneg_right c p.mahlerMeasure_nonneg)⟩
end EAC.ResultI.StrictCone.Newton16
end
