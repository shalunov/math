module
public import WeightedMixedDomination15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Uniform order-zero mass bound of *every* mixed coefficient; includes the
threefold displaced current with a polarized residual row. The test is merely
continuous, and the two widths are independent. -/
theorem mixed_uniform_variation {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (cl:CycleClosed S π) (p q:Fin r→Normal14.BP n)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (K:Set (Vec n)) (kc:IsCompact K):
    ∃C:ℝ,0≤C ∧ ∀ε δ:ℝ,0<ε→ε≤1→0<δ→δ≤1→∀(f:Vec n→ℂ),Continuous f→∀M:ℝ,0≤M→
       (∀x,‖f x‖≤M)→(∀x∉K,f x=0)→‖leviAction S π p q f (wall A ε) (wall B δ)‖≤M*C:=by
  obtain ⟨ρ,rs,rk,rr,r1⟩:=compact_plateau K kc
  let χ:=fun y=>(ρ y:ℂ)
  have cc:HasCompactSupport χ:=rk.comp_left (by simp : (0:ℝ)=(0:ℂ))
  have cont:Continuous ρ:=Complex.continuous_re.comp rs.continuous
  have one (P:Fin r→Normal14.BP n):∃T:ℝ,0≤T ∧ ∀ε δ:ℝ,0<ε→ε≤1→0<δ→δ≤1→(leviAction S π P P χ (wall A ε) (wall B δ)).re≤T:=by
    obtain ⟨L,⟨C,cn,bd⟩,_⟩:=wall_exact_limit S pr up π cl P P χ rs cc A B
    refine ⟨‖L‖+2*C,by positivity,fun ε δ ep e1 dp d1=>?_⟩
    let v:=leviAction S π P P χ (wall A ε) (wall B δ)
    have t:=bd ε δ ep dp
    change ‖v-L‖≤_ at t
    have d:(ε+δ)*C≤2*C:=mul_le_mul_of_nonneg_right (by linarith) cn
    exact (Complex.re_le_norm v).trans (by linarith [norm_le_norm_sub_add v L])
  obtain ⟨P,pn,pb⟩:=one p;obtain ⟨Q,qn,qb⟩:=one q
  refine ⟨P+Q,add_nonneg pn qn,?_⟩;intro ε δ ep e1 dp d1 f fc M mn ub off
  have fh:HasCompactSupport f:=HasCompactSupport.of_support_subset_isCompact kc (fun x hx=>by_contra fun no=>hx (off x no))
  have bd (x):‖f x‖≤M*ρ x:=by by_cases yes:x∈K
                              · simpa [r1 x yes] using ub x
                              · rw [off x yes,norm_zero];exact mul_nonneg mn (rr x).1
  have le:=mixed_domination pr up π p q f (fun y=>M*ρ y) fc fh (continuous_const.mul cont) rk.mul_left bd A B ep dp
  have eq (P:Fin r→Normal14.BP n):
      leviAction S π P P (fun x=>((M*ρ x:ℝ):ℂ)) (wall A ε) (wall B δ)=(M:ℂ)*leviAction S π P P χ (wall A ε) (wall B δ):=by
    simpa only [Complex.ofReal_mul] using leviAction_const_test S π P P (M:ℂ) χ (wall A ε) (wall B δ)
  rw [eq,eq] at le;simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at le
  exact le.trans (by rw [mul_add];exact add_le_add (mul_le_mul_of_nonneg_left (pb ε δ ep e1 dp d1) mn) (mul_le_mul_of_nonneg_left (qb ε δ ep e1 dp d1) mn))
end EAC.ResultI.Weighted15.Fan
end
