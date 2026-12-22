module
public import WeightedUniformAction15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem wall_first_comparison (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (p q:Fin r→MvPolynomial (Fin n) ℂ) (f:Vec n→ℂ) (fs:Smooth f) (fc:HasCompactSupport f)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):
    ∃C:ℝ,0≤C ∧ ∀(π:Vec n→Vec ((r+1)+1)),CycleClosed S π→∀ε δ η:ℝ,0<ε→0<δ→0<η→
      ‖leviAction S π p q f (wall A ε) (wall B η)-leviAction S π p q f (wall A δ) (wall B η)‖≤(ε+δ)*C:=by
  obtain ⟨C,cn,b⟩:=residual_uniform S pr up p q f fs fc B
  have lp:0≤Real.log (Fintype.card I):=Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=I))
  refine ⟨Real.log (Fintype.card I)*C,mul_nonneg lp cn,fun π cl ε δ η ep dp np=>?_⟩
  rw [leviAction_parts pr up cl _ _ _ _ _ fs (wall_smooth _ _) (wall_smooth _ _) fc,
      leviAction_parts pr up cl _ _ _ _ _ fs (wall_smooth _ _) (wall_smooth _ _) fc,
      ←leviAction_test_sub S pr up π p q (wall_smooth A ε) (wall_smooth A δ) (wall_smooth B η) fs fc]
  rw [←mul_assoc]
  exact b π _ ((wall_smooth A ε).sub (wall_smooth A δ)) _ (mul_nonneg (add_nonneg ep.le dp.le) lp) (wall_gap A ep dp) η np

theorem wall_joint_comparison (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (p q:Fin r→MvPolynomial (Fin n) ℂ) (f:Vec n→ℂ) (fs:Smooth f) (fc:HasCompactSupport f)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):
    ∃C:ℝ,0≤C ∧ ∀(π:Vec n→Vec ((r+1)+1)),CycleClosed S π→∀a b c d:ℝ,0<a→0<b→0<c→0<d→
      ‖leviAction S π p q f (wall A a) (wall B b)-leviAction S π p q f (wall A c) (wall B d)‖≤(a+b+c+d)*C:=by
  obtain ⟨M,mn,bm⟩:=wall_first_comparison S pr up p q f fs fc A B
  obtain ⟨N,nn,bn⟩:=wall_first_comparison S pr up p q f fs fc B A
  refine ⟨max M N,mn.trans (le_max_left ..),fun π cl a b c d ap bp cp dp=>?_⟩
  let F:=fun a b=>leviAction S π p q f (wall A a) (wall B b)
  have first:‖F a b-F c b‖≤(a+c)*max M N:=(bm π cl a c b ap cp bp).trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
  have second:‖F c b-F c d‖≤(b+d)*max M N:=by
    unfold F;rw [leviAction_symm _ _ _ _ _ (wall A c) (wall B b),leviAction_symm _ _ _ _ _ (wall A c) (wall B d)]
    exact (bn π cl b d c bp dp cp).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  change ‖F a b-F c d‖≤_
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add first second).trans ?_)
  exact le_of_eq (by ring)

/-- The genuine two-parameter mixed Hermitian current has a unique coefficient
limit, with a first-order error bound even for arbitrarily unequal positive
rates. The graph may be singular and its parameterized translates need not be
transverse. -/
theorem wall_exact_limit (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (cl:CycleClosed S π) (p q:Fin r→MvPolynomial (Fin n) ℂ)
    (f:Vec n→ℂ) (fs:Smooth f) (fc:HasCompactSupport f) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):
    ∃!L:ℂ,∃C:ℝ,0≤C ∧ ∀a b:ℝ,0<a→0<b→‖leviAction S π p q f (wall A a) (wall B b)-L‖≤(a+b)*C:=by
  obtain ⟨C,cn,bd⟩:=wall_joint_comparison S pr up p q f fs fc A B
  let F:=fun a b=>leviAction S π p q f (wall A a) (wall B b)
  let ε:=fun m:ℕ=>1/((m:ℝ)+1)
  have ep (m):0<ε m:=by dsimp [ε];positivity
  have el:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have anti (i j:ℕ) (ij:i≤j):ε j≤ε i:=by dsimp [ε];gcongr
  have cq:CauchySeq (fun m=>F (ε m) (ε m)):=by
    apply cauchySeq_of_le_tendsto_0' (fun m=>ε m*(4*C))
    · intro i j ij;rw [dist_eq_norm]
      apply (bd π cl _ _ _ _ (ep i) (ep i) (ep j) (ep j)).trans
      nlinarith [mul_le_mul_of_nonneg_right (anti i j ij) cn]
    · simpa using el.mul_const (4*C)
  obtain ⟨L,lim⟩:=cauchySeq_tendsto_of_complete cq
  have b (a b:ℝ) (ap:0<a) (bp:0<b):‖F a b-L‖≤(a+b)*C:=by
    have q:Tendsto (fun m=>((a+b+ε m+ε m)*C)) atTop (𝓝 ((a+b)*C)):=by
      simpa using (((tendsto_const_nhds (x:=a+b)).add el).add el).mul_const C
    exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x:=F a b)).sub lim).norm q (fun m=>bd π cl _ _ _ _ ap bp (ep m) (ep m))
  refine ⟨L,⟨C,cn,b⟩,?_⟩
  rintro L' ⟨K,kn,bk⟩
  have zz:Tendsto (fun m=>‖F (ε m) (ε m)-L'‖) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds (by simpa using (el.add el).mul_const K) (fun _=>norm_nonneg _) (fun m=>bk _ _ (ep m) (ep m))
  exact tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr zz) lim
end EAC.ResultI.Weighted15.Fan
end
