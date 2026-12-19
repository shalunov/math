module
public import ResultIReview
public import Mathlib.Analysis.Polynomial.CauchyBound
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

abbrev Eqn := Polynomial (Polynomial ℂ)
def spec (P : Eqn) (z : ℂ) := P.map (evalRingHom z)
def val (P : Eqn) (z w : ℂ) := (spec P z).eval w

theorem eval_cont (P : Eqn) : Continuous (fun q : ℂ × ℂ => val P q.1 q.2) := by
  induction P using Polynomial.induction_on with
  | C p =>
    simp only [val,spec,map_C,eval_C,coe_evalRingHom]
    exact p.continuous.comp continuous_fst
  | add p q hp hq =>
    simpa only [val,spec,Polynomial.map_add,eval_add] using! hp.add hq
  | monomial n p hp =>
    rw [pow_succ,← mul_assoc]
    simpa only [val,spec,Polynomial.map_mul,map_X,eval_mul,eval_X] using! hp.mul continuous_snd

theorem horizontal (P : Eqn) (w : ℂ) : Differentiable ℂ (fun z => val P z w) := by
  induction P using Polynomial.induction_on with
  | C p =>
    simp only [val,spec,map_C,eval_C,coe_evalRingHom]
    exact p.differentiable
  | add p q hp hq =>
    simpa only [val,spec,Polynomial.map_add,eval_add] using! hp.add hq
  | monomial n p hp =>
    rw [pow_succ,← mul_assoc]
    simpa only [val,spec,Polynomial.map_mul,map_X,eval_mul,eval_X] using! hp.mul_const w

/-- Polynomial divided difference, including its diagonal value. -/
theorem diff_poly (P : Eqn) :
    ∃ D : ℂ × ℂ × ℂ → ℂ, Continuous D ∧
      (∀ z y w, val P z y - val P z w = (y-w) * D (z,y,w)) ∧
      ∀ z y, D (z,y,y) = val (derivative P) z y := by
  induction P using Polynomial.induction_on with
  | C p => exact ⟨fun _ => 0,continuous_const,by simp [val,spec],by simp [val,spec]⟩
  | add p q hp hq =>
    obtain ⟨D,c,h,d⟩ := hp
    obtain ⟨E,c',h',d'⟩ := hq
    refine ⟨fun u => D u + E u,c.add c',?_,?_⟩
    · intro z y w
      rw [mul_add,← h,← h']
      simp only [val,spec,Polynomial.map_add,eval_add]
      ring
    · intro z y
      dsimp only
      rw [d,d']
      simp [val,spec]
  | monomial n p hp =>
    obtain ⟨D,c,h,d⟩ := hp
    rw [pow_succ,← mul_assoc]
    let Q := C p * X ^ n
    have hg : Continuous (fun u : ℂ × ℂ × ℂ => val Q u.1 u.2.2) :=
      (eval_cont Q).comp (continuous_fst.prodMk continuous_snd.snd)
    refine ⟨fun u => u.2.1 * D u + val Q u.1 u.2.2,
        (continuous_snd.fst.mul c).add hg,?_,?_⟩
    · intro z y w
      have he := h z y w
      simp only [Q,val,spec,Polynomial.map_mul,map_X,eval_mul,eval_X] at he ⊢
      linear_combination y * he
    · intro z y
      dsimp only
      rw [d,derivative_mul (g := X),derivative_X,mul_one]
      simp only [Q,val,spec,Polynomial.map_add,Polynomial.map_mul,map_X,eval_add,eval_mul,eval_X]
      ring


variable {P : Eqn} {a b : ℂ}

/-- Continuous roots over the regular locus are holomorphic along
every holomorphic base change. -/
theorem smooth_lift {g f : ℂ → ℂ} (hg : DifferentiableAt ℂ g a) (hf : ContinuousAt f a)
    (he : ∀ᶠ z in 𝓝 a, val P (g z) (f z) = 0)
    (hd : val (derivative P) (g a) (f a) ≠ 0) : DifferentiableAt ℂ f a := by
  obtain ⟨D,c,h,d⟩ := diff_poly P
  let H := fun z => val P (g z) (f a)
  have hH : DifferentiableAt ℂ H a := (horizontal P (f a) _).comp a hg
  let F := fun z => D (g z, f z, f a)
  have hF : ContinuousAt F a :=
    c.continuousAt.comp (hg.continuousAt.prodMk_nhds (hf.prodMk_nhds continuousAt_const))
  have ne : F a ≠ 0 := (d _ _).trans_ne hd
  have ht := (hasDerivAt_iff_tendsto_slope.mp hH.hasDerivAt).neg.div
    (hF.tendsto.mono_left nhdsWithin_le_nhds) ne
  suffices HasDerivAt f (-deriv H a / F a) a from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  apply ht.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (hF.eventually_ne ne).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hn hz'
  have hh := h (g z) (f z) (f a)
  rw [hz,zero_sub] at hh
  have hh' : -H z = (f z - f a) * F z := hh
  have h0 : H a = 0 := he.self_of_nhds
  simp only [Pi.div_apply,slope_def_field,h0,sub_zero,← neg_div,hh']
  field_simp

theorem unique_local (hd : val (derivative P) a b ≠ 0) :
    ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (a,b,b),
    val P q.1 q.2.1 = 0 → val P q.1 q.2.2 = 0 → q.2.1 = q.2.2 := by
  obtain ⟨D,c,h,d⟩ := diff_poly P
  filter_upwards [c.continuousAt.eventually_ne ((d a b).trans_ne hd)] with q hn hy hw
  have hh := h q.1 q.2.1 q.2.2
  rw [hy,hw,sub_zero] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hn)

theorem root_near (hm : P.Monic) (hb : val P a b = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 a, ∃ y, val P z y = 0 ∧ dist y b < ε := by
  have h := ((horizontal P b a).continuousAt.norm).eventually
    (gt_mem_nhds (show ‖val P a b‖ < ε ^ P.natDegree by rw [hb,norm_zero]; positivity))
  filter_upwards [h] with z hz
  let Q := spec P z
  have hq : Q.Monic := hm.map _
  have hs := IsAlgClosed.splits Q
  change ‖Q.eval b‖ < _ at hz
  rw [hs.eval_eq_prod_roots_of_monic hq] at hz
  by_contra! hn
  have hle := Multiset.prod_map_le_prod_map₀ (fun _ : ℂ => ε) (fun w => ‖b-w‖)
    (s := Q.roots) (by intros; exact hε.le) (by
      intro w hw
      rw [← dist_eq_norm, dist_comm]
      exact hn w ((mem_roots hq.ne_zero).mp hw))
  rw [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at hle
  have deg : Q.natDegree = P.natDegree := hm.natDegree_map _
  rw [deg] at hle
  apply hz.not_ge
  let N : ℂ →* ℝ := ⟨⟨norm,norm_one⟩,norm_mul⟩
  change _ ≤ N _
  rw [← Q.roots.prod_hom' N (fun x => b - x)]
  exact hle



/-- A bound uniform over each closed base disk, including singular fibers. -/
theorem bounded (hm : P.Monic) (r : ℝ) :
    ∃ B : ℝ, ∀ z ∈ closedBall (0:ℂ) r, ∀ y, val P z y = 0 → ‖y‖ ≤ B := by
  choose b hb using fun i => (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
    (P.coeff i).continuous.continuousOn
  let B := (Finset.range P.natDegree).sup fun i => (b i).toNNReal
  refine ⟨↑(B + 1),fun z hz y hy => ?_⟩
  have hq : (spec P z).Monic := hm.map _
  have h1 : ‖y‖₊ < (spec P z).cauchyBound := IsRoot.norm_lt_cauchyBound hq.ne_zero hy
  apply (show ‖y‖ < ((spec P z).cauchyBound : ℝ) from h1).le.trans
  apply NNReal.coe_le_coe.mpr
  rw [cauchyBound,hq.leadingCoeff,nnnorm_one,div_one,show (spec P z).natDegree = P.natDegree
    from hm.natDegree_map _]
  apply add_le_add_left
  refine Finset.sup_le fun i hi => le_trans ?_ (Finset.le_sup
    (f := fun i => (b i).toNNReal) hi)
  rw [spec,coeff_map,coe_evalRingHom]
  exact NNReal.coe_le_coe.mp ((hb i z hz).trans (Real.le_coe_toNNReal _))

abbrev locus (P : Eqn) (r : ℝ) :=
  {q : ℂ × ℂ | q.1 ∈ closedBall (0:ℂ) r ∧ val P q.1 q.2 = 0}

def proj {P : Eqn} {r : ℝ} (q : locus P r) := q.val.1

theorem compact_locus (hm : P.Monic) (r : ℝ) : IsCompact (locus P r) := by
  obtain ⟨B,hB⟩ := bounded hm r
  refine ((isCompact_closedBall (0:ℂ) r).prod (isCompact_closedBall (0:ℂ) B)).of_isClosed_subset
    ((isClosed_closedBall.preimage continuous_fst).inter (isClosed_eq (eval_cont P) continuous_const)) ?_
  exact fun q hq => ⟨hq.1,by simpa [mem_closedBall] using hB q.1 hq.1 _ hq.2⟩

end Branch
end EAC.ResultI
end
