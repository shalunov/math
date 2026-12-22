module
public import StrictTropLine14

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {W : Set (Point n)}

def logvec (y : Vec n) : Fin n → ℝ := fun i => Real.log ‖y i‖

theorem log_chi (a : Row n) (y : Vec n) (hy : Torus y) :
    Real.log ‖chi a y‖ = wt a (logvec y) := by
  classical
  simp only [chi,norm_prod]
  rw [Real.log_prod]
  · simp [wt,logvec,norm_zpow,Real.log_zpow]
  · exact fun i _ => norm_ne_zero_iff.mpr (zpow_ne_zero _ (hy i))

/-- Any actual normalized logarithmic limit is tropical for the checkpoint's
all-Laurent-relations definition. The scaling is positive and tends to zero. -/
theorem log_limit {I : Type} {l : Filter I} [l.NeBot]
    (p : I → Point n) (inside : ∀ j, p j ∈ W) (tor : ∀ j, Torus (p j).2)
    (b : I → ℝ) (pos : ∀ j, 0 < b j) (zero : Tendsto b l (𝓝 0))
    (w : Fin n → ℝ) (lim : Tendsto (fun j => b j • logvec (p j).2) l (𝓝 w)) :
    w ∈ Trop W := by
  classical
  intro m a ha c hn rel i
  by_contra! alone
  let F (k : Fin m) (j : I) := c k * chi (a k) (p j).2
  have hn' (k : Fin m) (j : I) : F k j ≠ 0 := mul_ne_zero (hn k)
    (mon_torus (fun _ : Fin 1 => a k) (tor j) 0)
  have rate (k : Fin m) : Tendsto (fun j => b j * Real.log ‖F k j‖) l (𝓝 (wt (a k) w)) := by
    have C : Continuous (wt (a k)) := by unfold wt; fun_prop
    have H := (zero.mul_const (Real.log ‖c k‖)).add (C.continuousAt.tendsto.comp lim)
    rw [zero_mul,zero_add] at H
    apply H.congr
    intro j
    have nz : chi (a k) (p j).2 ≠ 0 := mon_torus (fun _ : Fin 1 => a k) (tor j) 0
    dsimp only [F,Function.comp_apply]
    rw [wt_smul,norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hn k))
      (norm_ne_zero_iff.mpr nz),log_chi _ _ (tor j)]
    ring
  have small (k : Fin m) (hne : k ≠ i) : Tendsto (fun j => F k j / F i j) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hr := (rate k).sub (rate i)
    have le' := zero.mul_const (Real.log ε)
    rw [zero_mul] at le'
    have lt := hr.eventually_lt le' (sub_neg.mpr (alone k hne))
    filter_upwards [lt] with j hj
    rw [dist_zero_right,norm_div]
    apply (Real.log_lt_log_iff (div_pos (norm_pos_iff.mpr (hn' k j)) (norm_pos_iff.mpr (hn' i j))) hε).mp
    rw [Real.log_div (norm_ne_zero_iff.mpr (hn' k j)) (norm_ne_zero_iff.mpr (hn' i j))]
    apply lt_of_mul_lt_mul_left (a := b j) _ (pos j).le
    rwa [mul_sub]
  have total := tendsto_finsetSum (f := fun k j => F k j / F i j)
    (a := fun k => if k = i then (1 : ℂ) else 0) Finset.univ (x := l) (by
      intro k _
      split
      · subst k; simpa [hn'] using (tendsto_const_nhds (x := (1:ℂ)) (f := l))
      · exact small k (by assumption))
  have hsum : (fun j => ∑ k, F k j / F i j) = fun _ => 0 := by
    funext j
    rw [← Finset.sum_div, show (∑ k, F k j) = 0 from rel _ (inside j),zero_div]
  simp only [hsum,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at total
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds total)

/-- Unbounded logarithmic modulus supplies an actual nonzero tropical weight
without taking the converse direction of a tropical fundamental theorem. -/
theorem nonzero_trop (hc : ClosedG W)
    (escape : ∀ R : ℝ, ∃ p ∈ W, R < ‖logvec p.2‖) :
    ∃ w ∈ Trop W, w ≠ 0 := by
  choose p hp hR using fun j : ℕ => escape ((j : ℝ)+1)
  let b (j : ℕ) := ‖logvec (p j).2‖⁻¹
  let u (j : ℕ) := b j • logvec (p j).2
  have pos (j : ℕ) : 0 < ‖logvec (p j).2‖ := lt_trans (by positivity) (hR j)
  have hu (j : ℕ) : u j ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [u,b,norm_smul,inv_mul_cancel₀ (pos j).ne']
  obtain ⟨z,hz,φ,hmono,hlim⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq hu
  have ht : Tendsto b atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun j : ℕ => (show (j : ℝ) ≤ ‖logvec (p j).2‖ by linarith [hR j]))
      tendsto_natCast_atTop_atTop
  exact ⟨z,log_limit (p ∘ φ) (fun j => hp _) (fun j => hc.1 _ (hp _))
    (b ∘ φ) (fun j => inv_pos.mpr (pos _)) (ht.comp hmono.tendsto_atTop) z hlim,
    fun e => by simp [e] at hz⟩

end EAC.ResultI.StrictCone
end
