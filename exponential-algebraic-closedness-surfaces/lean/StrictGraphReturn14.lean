module
public import StrictCompactReturn14
public import Mathlib.Topology.UniformSpace.UniformApproximation
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {d n : ℕ}

/-- One-scale sections in the *actual* moving base b+t•z. Only the
scaled derivatives, not the unbounded translations p(b), need converge. -/
def ScaledDerivatives (p : ℕ→Vec d→Vec n) (b : ℕ→Vec d) (t : ℕ→ℂ) (J : Vec d →L[ℂ] Vec n) :=
  ∀ R : ℝ, 0<R → ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ z∈closedBall (0:Vec d) R,
    DifferentiableAt ℂ (p j) (b j+t j • z) ∧ ‖t j • fderiv ℂ (p j) (b j+t j • z)-J‖≤ε

def increment (p : ℕ→Vec d→Vec n) (b : ℕ→Vec d) (t : ℕ→ℂ) (j : ℕ) (z : Vec d) :=
  p j (b j+t j • z)-p j (b j)

theorem increment_uniform (p : ℕ→Vec d→Vec n) (b : ℕ→Vec d) (t : ℕ→ℂ) (J : Vec d →L[ℂ] Vec n)
    (h : ScaledDerivatives p b t J) (K : Set (Vec d)) (hb : Bornology.IsBounded K) :
    TendstoUniformlyOn (increment p b t) J atTop K := by
  obtain ⟨R,Rpos,hK⟩ := hb.subset_closedBall_lt 0 (0:Vec d)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  let δ := ε/(R+1)
  have dp : 0<δ := div_pos ep (by positivity)
  filter_upwards [h R Rpos δ dp] with j hj z hz
  let g (x : Vec d) := p j (b j+t j • x)
  let D (x : Vec d) := t j • fderiv ℂ (p j) (b j+t j • x)
  have deriv (x) (hx : x∈closedBall (0:Vec d) R) : HasFDerivAt g (D x) x := by
    have inner := ((hasFDerivAt_id (𝕜 := ℂ) x).const_smul (t j)).const_add (b j)
    have main := (hj x hx).1.hasFDerivAt.comp x inner
    have cl : (fderiv ℂ (p j) (b j+t j • x)).comp (t j • ContinuousLinearMap.id ℂ (Vec d)) = D x := by
      apply ContinuousLinearMap.ext
      intro v; simp [D]
    rw [← cl]
    exact main
  have est := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (fun x hx=>(deriv x hx).hasFDerivWithinAt)
    (fun x hx=>(hj x hx).2) (convex_closedBall (0:Vec d) R) (Metric.mem_closedBall_self Rpos.le) (hK hz)
  have ed : ‖increment p b t j z - J z‖ ≤ δ*‖z‖ := by simpa only [g,smul_zero,add_zero,sub_zero,increment] using est
  rw [dist_comm,dist_eq_norm]
  apply lt_of_le_of_lt ed
  have zz : ‖z‖≤R := by simpa [mem_closedBall] using hK hz
  calc δ*‖z‖ ≤ δ*R := mul_le_mul_of_nonneg_left zz dp.le
       _ < δ*(R+1) := mul_lt_mul_of_pos_left (lt_add_one _) dp
       _ = ε := div_mul_cancel₀ _ (by positivity)

theorem uniform_on_compact_of_moving {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (g : ℕ→E→F) (f : E→F) {K : Set E} (compact : IsCompact K) (ct : ContinuousOn f K)
    (moving : ∀ (j : ℕ→ℕ),Tendsto j atTop atTop→∀ (v : ℕ→E),(∀i,v i∈K)→
      ∀ x∈K,Tendsto v atTop (𝓝 x)→Tendsto (fun i=>g (j i) (v i)) atTop (𝓝 (f x))) :
    TendstoUniformlyOn g f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  by_contra! bad
  obtain ⟨ε,pos,hε⟩ := bad
  have test (k : ℕ) : ∃ j≥k,∃v∈K,ε≤dist (f v) (g j v) := (frequently_atTop.mp hε) k
  choose j hi v mem fail using test
  obtain ⟨a,ha,k,mono,lim⟩ := compact.tendsto_subseq mem
  have t := moving (j ∘ k) ((tendsto_atTop_mono hi tendsto_id).comp mono.tendsto_atTop)
    (v ∘ k) (fun i=>mem _) a ha lim
  have t' := (ct a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall (fun i=>mem _)⟩)
  have low := (t'.dist t).eventually_lt_const (show dist (f a) (f a)<ε by simpa using pos)
  obtain ⟨i,lt⟩ := low.exists
  exact lt.not_ge (fail (k i))

theorem exponential_graph_return (p : ℕ→Vec d→Vec n) (b : ℕ→Vec d) (t : ℕ→ℂ)
    (h : ℕ→Vec n) (phase : Vec n) (J : Vec d →L[ℂ] Vec n)
    (der : ScaledDerivatives p b t J) (ph : Tendsto (fun j=>expo (p j (b j)-h j)) atTop (𝓝 phase))
    (K : Set (Vec d)) (compact : IsCompact K) :
    TendstoUniformlyOn (fun j z=>expo (p j (b j+t j • z)-h j))
      (fun z i=>phase i * Complex.exp (J z i)) atTop K := by
  have cont : Continuous (fun z i=>phase i * Complex.exp (J z i)) :=
    continuous_pi fun i=>continuous_const.mul (Complex.continuous_exp.comp ((continuous_apply i).comp J.continuous))
  apply uniform_on_compact_of_moving _ _ compact cont.continuousOn
  intro j top v mem a ha lim
  have un := (increment_uniform p b t J der K compact.isBounded).seq_tendstoUniformlyOn j top
  have inc := un.tendsto_comp (J.continuous.continuousWithinAt (s := K) (x := a))
    (tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall mem⟩)
  apply tendsto_pi_nhds.mpr
  intro i
  have φ := (tendsto_pi_nhds.mp (ph.comp top)) i
  have δ := (tendsto_pi_nhds.mp inc) i
  have P := φ.mul (Complex.continuous_exp.continuousAt.tendsto.comp δ)
  refine P.congr' (.of_forall fun l => ?_)
  change Complex.exp (p (j l) (b (j l)) i-h (j l) i) * Complex.exp (p (j l) (b (j l)+t (j l) • v l) i-p (j l) (b (j l)) i) = _
  rw [← Complex.exp_add]
  change Complex.exp _ = Complex.exp (p (j l) (b (j l)+t (j l) • v l) i-h (j l) i)
  congr 1
  abel
end EAC.ResultI.Return14
end
