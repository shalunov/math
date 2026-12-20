module

public import SKRealSpectralHeat
public import SKFockCompactSpectral
public import SKRealSpectralStrong
public import SKSpectralHeatSplit
public import SKStrongDuhamelCalculus
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section
open Set Filter
open scoped InnerProductSpace lp ENNReal Topology
namespace SK.Slab18
open SK.PhysicalRenewal.Mehl
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 800000

theorem sqsum (b : HilbertBasis I ℝ E) (x : E) :
    HasSum (fun i => (b.repr x i)^2) (‖x‖^2) := by
  rw [←real_inner_self_eq_norm_sq]
  convert! b.hasSum_inner_mul_inner x x using 1
  funext i
  rw [b.repr_apply_apply,real_inner_comm x,pow_two]

theorem norm_le_of_repr (b : HilbertBasis I ℝ E) (x y : E) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |b.repr x i| ≤ r * |b.repr y i|) : ‖x‖ ≤ r*‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow]
  apply hasSum_le _ (sqsum b x) ((sqsum b y).mul_left (r^2))
  intro i
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rwa [sq_abs,mul_pow,sq_abs] at hh

def mult (b : HilbertBasis I ℝ E) (w : I → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |w i| ≤ r) : E →L[ℝ] E :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((realDiagonal w r hr h).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem mult_apply (b : HilbertBasis I ℝ E) (w : I → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |w i| ≤ r) (x : E) (i : I) :
    b.repr (mult b w hr h x) i = w i * b.repr x i := by
  change b.repr (b.repr.symm (realDiagonal w r hr h (b.repr x))) i = _
  rw [b.repr.apply_symm_apply,realDiagonal_at]

theorem mult_norm (b : HilbertBasis I ℝ E) (w : I → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |w i| ≤ r) : ‖mult b w hr h‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply norm_le_of_repr b _ _ hr
  intro i
  rw [mult_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

theorem mult_symm (b : HilbertBasis I ℝ E) (w : I → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |w i| ≤ r) : (mult b w hr h).IsSymmetric := by
  intro u v
  change ⟪mult b w hr h u,v⟫_ℝ = ⟪u,mult b w hr h v⟫_ℝ
  rw [←b.repr.inner_map_map,←b.repr.inner_map_map,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [Real.inner_apply,Real.inner_apply,mult_apply,mult_apply]
  ring

theorem mult_compact [CompleteSpace E] (b : HilbertBasis I ℝ E) (w : I → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |w i| ≤ r) (fin : ∀ ε : ℝ, 0 < ε → {i | ε ≤ |w i|}.Finite) :
    IsCompactOperator (mult b w hr h) := by
  classical
  let P (i : I) : E →L[ℝ] E := (innerSL ℝ (b i)).smulRight (w i • b i)
  have hc (i : I) : IsCompactOperator (P i) := by
    let L := (1 : ℝ →L[ℝ] ℝ).smulRight (w i • b i)
    exact (isCompactOperator_of_locallyCompactSpace_rng L).comp_clm (innerSL ℝ (b i))
  have hc' (s : Finset I) : IsCompactOperator (∑ i ∈ s, P i : E →L[ℝ] E) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hc i).add ih
  have closed : IsClosed {T : E →L[ℝ] E | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  change mult b w hr h ∈ {T : E →L[ℝ] E | IsCompactOperator T}
  rw [←closed.closure_eq]
  rw [Metric.mem_closure_iff]
  intro ε he
  let s := (fin (ε/2) (by positivity)).toFinset
  refine ⟨∑ i ∈ s, P i,hc' s,?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ ε/2 by positivity) ?_) (by linarith)
  intro x
  apply norm_le_of_repr b _ _ (by positivity)
  intro i
  have hPi (j : I) : b.repr (P j x) i = if i=j then w i*b.repr x i else 0 := by
    change b.repr (⟪b j,x⟫_ℝ • w j • b j) i = _
    rw [map_smul,map_smul,b.repr_self,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,
      Pi.smul_apply,smul_eq_mul,smul_eq_mul,b.repr_apply_apply]
    by_cases hij : i=j
    · subst j; simp [mul_comm]
    · simp [hij]
  have hsum : b.repr ((∑ j ∈ s, P j : E →L[ℝ] E) x) i =
      if i ∈ s then w i*b.repr x i else 0 := by
    rw [sum_apply,map_sum,lp.coeFn_sum,Finset.sum_apply]
    simp_rw [hPi]
    simp
  rw [sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,mult_apply,hsum]
  split
  · rw [sub_self,abs_zero]; positivity
  · rename_i hi
    rw [sub_zero,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simp only [s,Set.Finite.mem_toFinset] at hi
    change ¬ ε / 2 ≤ |w i| at hi
    exact (not_le.mp hi).le


/-- Resolvent of D - B in the full space. The diagonal cut is used only to
prove compactness. The inverse itself acts on every coefficient. -/
theorem shifted [CompleteSpace E] (b : HilbertBasis I ℝ E) (d : I → ℝ)
    (B : E →L[ℝ] E) (sym : B.IsSymmetric) (c : ℝ)
    (lo : ∀ i, 1 + ‖B‖ ≤ d i + c) (finite : ∀ r, {i | d i ≤ r}.Finite) :
    ∃ T : E →L[ℝ] E, IsCompactOperator T ∧ T.IsSymmetric ∧
      ∀ x i, b.repr (x + B (T x)) i = (d i + c) * b.repr (T x) i := by
  let w i := (d i + c)⁻¹
  let r := (1 + ‖B‖)⁻¹
  have pos (i) : 0 < d i + c := lt_of_lt_of_le (by positivity) (lo i)
  have hr : 0 ≤ r := by unfold r; positivity
  have hw (i) : |w i| ≤ r := by
    rw [abs_of_pos (show 0 < w i from inv_pos.mpr (pos i))]
    exact (inv_le_inv₀ (pos i) (by positivity : 0 < 1 + ‖B‖)).mpr (lo i)
  let S := mult b w hr hw
  have hs : S.IsSymmetric := mult_symm b w hr hw
  have hc : IsCompactOperator S := by
    apply mult_compact
    intro ε he
    apply (finite (ε⁻¹-c)).subset
    intro i hi
    change ε ≤ |(d i+c)⁻¹| at hi
    rw [abs_of_pos (inv_pos.mpr (pos i))] at hi
    exact (le_sub_iff_add_le).mpr ((le_inv_comm₀ he (pos i)).mp hi)
  have small : ‖B * S‖ < 1 := by
    refine lt_of_le_of_lt ((norm_mul_le B S).trans
      (mul_le_mul_of_nonneg_left (mult_norm b w hr hw) (norm_nonneg _))) ?_
    unfold r
    rw [←div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  let U := Units.oneSub (B*S) small
  let L : E →L[ℝ] E := ↑(U⁻¹)
  let T := S.comp L
  have eq (x : E) : L x = x + B (T x) := by
    have hl : (1 - B*S)*L = 1 := U.val_inv
    have h : L x - B (T x) = x :=
      congrArg (fun P : E →L[ℝ] E => P x) hl
    exact sub_eq_iff_eq_add.mp h
  refine ⟨T,hc.comp_clm L,?_,?_⟩
  · intro x y
    have h : ⟪T x,L y⟫_ℝ = ⟪L x,T y⟫_ℝ := hs (L x) (L y)
    change ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ
    have hb : ⟪B (T x),T y⟫_ℝ = ⟪T x,B (T y)⟫_ℝ := sym _ _
    rw [eq y,eq x,inner_add_right,inner_add_left,hb] at h
    exact add_right_cancel h
  · intro x i
    rw [←eq]
    change _ = _ * b.repr (mult b w hr hw (L x)) i
    rw [mult_apply,←mul_assoc,mul_inv_cancel₀ (pos i).ne',one_mul]

theorem sublevel_of_heat (d : I → ℝ) (trace : Summable (fun i => Real.exp (-d i)))
    (r : ℝ) : {i | d i ≤ r}.Finite := by
  have h := trace.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-r)))
  apply (show {i | ¬ Real.exp (-d i) < Real.exp (-r)}.Finite from h).subset
  intro i hi
  exact not_lt.mpr (Real.exp_le_exp.mpr (neg_le_neg hi))

/-- Coefficient form of the exact unbounded eigenproblem. -/
def equation (b : HilbertBasis I ℝ E) (d : I → ℝ) (B : E →L[ℝ] E) (u : E) (e : ℝ) :=
  ∀ i, b.repr (B u) i = (d i - e) * b.repr u i

theorem modes [CompleteSpace E] (b : HilbertBasis I ℝ E) (d : I → ℝ)
    (B : E →L[ℝ] E) (sym : B.IsSymmetric) (A : ℝ) (lo : ∀ i, -A ≤ d i)
    (trace : Summable (fun i => Real.exp (-d i))) :
    ∃ (J : Type) (a : HilbertBasis J ℝ E) (e : J → ℝ), ∀ j, equation b d B (a j) (e j) := by
  let c := 1 + ‖B‖ + A
  obtain ⟨T,hc,hs,he⟩ := shifted b d B sym c (fun i => by unfold c; linarith [lo i])
    (sublevel_of_heat d trace)
  obtain ⟨J,a,μ,hμ⟩ := SKFock.exists_real_compact_hilbert_basis T hc hs
  refine ⟨J,a,fun j => (μ j)⁻¹ - c,?_⟩
  intro j i
  have hn : μ j ≠ 0 := by
    intro h
    have h0 : a j = 0 := by
      apply b.repr.injective
      apply lp.ext
      funext k
      simpa [hμ,h] using he (a j) k
    have := a.orthonormal.norm_eq_one j
    simp [h0] at this
  have h := he (a j) i
  rw [hμ,map_smul,map_add,map_smul,map_smul,lp.coeFn_add,Pi.add_apply,
    lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at h
  apply mul_left_cancel₀ hn
  rw [←mul_assoc,sub_sub_eq_add_sub,mul_sub,mul_inv_cancel₀ hn]
  linarith

variable {J : Type}

theorem lower (b : HilbertBasis I ℝ E) (d : I → ℝ) (B : E →L[ℝ] E)
    {A : ℝ} (lo : ∀ i, -A ≤ d i) {x : E} {e : ℝ} (eq : equation b d B x e) (hu : ‖x‖=1) :
    -(A + ‖B‖) ≤ e := by
  by_contra! h
  have h' : ‖B‖ < -A-e := by linarith
  have pos : 0 < -A-e := (norm_nonneg _).trans_lt h'
  have hn : ‖x‖ ≤ (-A-e)⁻¹ * ‖B x‖ := by
    apply norm_le_of_repr b _ _ (inv_pos.mpr pos).le
    intro i
    rw [eq,abs_mul,le_inv_mul_iff₀ pos]
    exact mul_le_mul_of_nonneg_right (((sub_le_sub (lo i) (le_refl e))).trans
      (le_abs_self _)) (abs_nonneg _)
  rw [le_inv_mul_iff₀ pos,hu,mul_one] at hn
  have hb := B.le_opNorm x
  rw [hu,mul_one] at hb
  exact h'.not_ge (hn.trans hb)

theorem exp_bound (b : HilbertBasis I ℝ E) (d : I → ℝ) (B : E →L[ℝ] E)
    {A : ℝ} (lo : ∀ i, -A ≤ d i) {x : E} {e t : ℝ}
    (eq : equation b d B x e) (hu : ‖x‖=1) (ht : 0 < t) :
    Real.exp (-t*e) ≤ Real.exp (t*‖B‖) *
       ∑' i, Real.exp (-t*d i)*(b.repr x i)^2 := by
  have h1 := sqsum b x
  rw [hu,one_pow] at h1
  have h2 : HasSum (fun i => b.repr x i * b.repr (B x) i) ⟪x,B x⟫_ℝ := by
    convert! b.hasSum_inner_mul_inner x (B x) using 1
    funext i
    rw [b.repr_apply_apply,b.repr_apply_apply,real_inner_comm x]
  have h3 : ⟪x,B x⟫_ℝ ≤ ‖B‖ :=
    calc
      _ ≤ ‖x‖ * ‖B x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖B‖*‖x‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = _ := by rw [hu,one_mul,mul_one]
  let p := t*‖B‖
  let g := Real.exp (-t*e)
  have hg : 0 < g := Real.exp_pos _
  have hw : Summable (fun i => Real.exp (-t*d i)*(b.repr x i)^2) := by
    apply Summable.of_nonneg_of_le (fun i => by positivity) _ (h1.summable.mul_left (Real.exp (t*A)))
    intro i
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [lo i])) (sq_nonneg _)
  have h4 := ((h1.mul_left (1+p)).sub (h2.mul_left t)).mul_left g
  refine le_trans ?_ (hasSum_le ?_ h4 (hw.hasSum.mul_left (Real.exp p)))
  · change g ≤ g * ((1+p)*1-t*⟪x,B x⟫_ℝ)
    unfold p
    exact le_mul_of_one_le_right hg.le (by nlinarith)
  intro i
  simp only [eq i]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (p-t*d i+t*e))
    (mul_nonneg hg.le (sq_nonneg (b.repr x i)))
  change g*((1+p)*(b.repr x i)^2-t*(b.repr x i*((d i-e)*b.repr x i))) ≤ _
  calc
    _ = (p-t*d i+t*e+1)*(g*(b.repr x i)^2) := by ring
    _ ≤ _ := h
    _ = _ := by
      unfold g
      rw [←mul_assoc,←Real.exp_add,show p-t*d i+t*e+ -t*e=p+ -t*d i by ring,Real.exp_add,mul_assoc]

theorem heat_sum (b : HilbertBasis I ℝ E) (d : I → ℝ) (B : E →L[ℝ] E)
    {A : ℝ} (lo : ∀ i, -A ≤ d i) (a : HilbertBasis J ℝ E) (e : J → ℝ)
    (eq : ∀ j, equation b d B (a j) (e j)) {t : ℝ} (ht : 0<t)
    (tr : Summable (fun i => Real.exp (-t*d i))) :
    Summable (fun j => Real.exp (-t*e j)) := by
  classical
  let g i j := Real.exp (-t*d i) * (b.repr (a j) i)^2
  have h2 (i) : HasSum (g i) (Real.exp (-t*d i)) := by
    have h := sqsum a (b i)
    rw [b.orthonormal.norm_eq_one,one_pow] at h
    simpa only [g,HilbertBasis.repr_apply_apply,real_inner_comm (b i),mul_one] using
      h.mul_left (Real.exp (-t*d i))
  have hg : Summable (fun z : I × J => g z.1 z.2) := by
    rw [summable_prod_of_nonneg (fun z => by unfold g; positivity)]
    refine ⟨fun i => (h2 i).summable,?_⟩
    exact tr.congr (fun i => (h2 i).tsum_eq.symm)
  have hs : Summable (fun z : J × I => g z.2 z.1) := (Equiv.prodComm J I).summable_iff.mpr hg
  have hh := (summable_prod_of_nonneg (f:=fun z : J × I => g z.2 z.1)
    (fun z => by unfold g; positivity)).mp hs
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun j => exp_bound b d B lo (eq j) (a.orthonormal.norm_eq_one j) ht)
    (hh.2.mul_left _)

theorem reindex [CompleteSpace E] [Countable I] [Infinite I]
    (b : HilbertBasis I ℝ E) (d : I → ℝ) (B : E →L[ℝ] E)
    (sym : B.IsSymmetric) {A : ℝ} (lo : ∀ i, -A ≤ d i)
    (tr : ∀ t : ℝ, 0 < t → Summable (fun i => Real.exp (-t*d i))) :
    ∃ (a : HilbertBasis I ℝ E) (e : I → ℝ), (∀ i, equation b d B (a i) (e i)) ∧
       (∀ i, -(A+‖B‖) ≤ e i) ∧ (∀ t : ℝ, 0<t → Summable (fun i => Real.exp (-t*e i))) := by
  classical
  obtain ⟨K,u,ee,h⟩ := modes b d B sym A lo (by simpa using tr 1 one_pos)
  have su := heat_sum b d B lo u ee h zero_lt_one (tr 1 one_pos)
  have : Countable K := by
    have hc := su.countable_support
    rw [show Function.support (fun i => Real.exp (-1*ee i)) = Set.univ by
          ext i; simp [Function.mem_support,Real.exp_ne_zero]] at hc
    exact Set.countable_univ_iff.mp hc
  have : Infinite K := by
    by_contra! hk
    let := Fintype.ofFinite K
    let : FiniteDimensional ℝ E := Module.Finite.of_basis u.toOrthonormalBasis.toBasis
    exact Infinite.not_finite b.orthonormal.linearIndependent.finite
  let : Denumerable I := (nonempty_denumerable I).some
  let : Denumerable K := (nonempty_denumerable K).some
  let φ : I ≃ K := (Denumerable.eqv I).trans (Denumerable.eqv K).symm
  have hv := u.orthonormal.comp φ φ.injective
  have hd : ⊤ ≤ (Submodule.span ℝ (Set.range (u ∘ φ))).topologicalClosure := by
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,u.dense_span]
  let a := HilbertBasis.mk hv hd
  have ha : (a : I → E) = u ∘ φ := HilbertBasis.coe_mk hv hd
  have hh (i) : equation b d B (a i) ((ee ∘ φ) i) := by rw [ha]; exact h _
  exact ⟨a,ee ∘ φ,hh,fun i => lower b d B lo (hh i) (a.orthonormal.norm_eq_one i),
    fun t ht => heat_sum b d B lo a _ hh ht (tr t ht)⟩
end SK.Slab18

-- REPORTS
#check SK.Slab18.sqsum
#print axioms SK.Slab18.sqsum
#check SK.Slab18.norm_le_of_repr
#print axioms SK.Slab18.norm_le_of_repr
#check SK.Slab18.mult_apply
#print axioms SK.Slab18.mult_apply
#check SK.Slab18.mult_norm
#print axioms SK.Slab18.mult_norm
#check SK.Slab18.mult_symm
#print axioms SK.Slab18.mult_symm
#check SK.Slab18.mult_compact
#print axioms SK.Slab18.mult_compact
#check SK.Slab18.shifted
#print axioms SK.Slab18.shifted
#check SK.Slab18.sublevel_of_heat
#print axioms SK.Slab18.sublevel_of_heat
#check SK.Slab18.modes
#print axioms SK.Slab18.modes
#check SK.Slab18.lower
#print axioms SK.Slab18.lower
#check SK.Slab18.exp_bound
#print axioms SK.Slab18.exp_bound
#check SK.Slab18.heat_sum
#print axioms SK.Slab18.heat_sum
#check SK.Slab18.reindex
#print axioms SK.Slab18.reindex
