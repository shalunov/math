module
public import GenericLocus14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open SurfaceCount SurfaceSigns
variable {n : ℕ}

def grad (f : Space n → ℝ) (z : Space n) : Space n →L[ℝ] ℝ :=
  ∑ i, delta i f z • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

theorem centered_line {f : ℝ → ℝ} {d : ℝ → ℝ} {x y c E : ℝ} {S : Set ℝ} (hc : Convex ℝ S)
    (hx : x ∈ S) (hy : y ∈ S) (hd : ∀ s ∈ S, HasDerivAt f (d s) s)
    (hb : ∀ s ∈ S, |d s - c| ≤ E) : |f y-f x-c*(y-x)| ≤ E*|y-x| := by
  let g (s : ℝ) := f s - c*s
  have hg (s) (hs : s ∈ S) : HasDerivAt g (d s - c) s := (hd s hs).sub (by simpa using (hasDerivAt_id' s).const_mul c)
  have H := hc.norm_image_sub_le_of_norm_deriv_le (f := g) (fun s hs => (hg s hs).differentiableAt)
    (fun s hs => by rw [(hg s hs).deriv,Real.norm_eq_abs];exact hb s hs) hx hy
  simpa only [Real.norm_eq_abs,g,show f y-c*y-(f x-c*x) = f y-f x-c*(y-x) by ring] using H

theorem coordinate_chain {S : Set (Space 2)} (hs : IsOpen S) {f : Space 2 → ℝ} {z : Space 2}
    (hz : z ∈ S)
    (hd : ∀ w ∈ S, ∀ i : Fin 2, DifferentiableAt ℝ (fun t => f (Function.update w i t)) (w i))
    (hc : ∀ i : Fin 2, ContinuousAt (delta i f) z) : HasFDerivAt f (grad f z) z := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  have ep : 0 < ε/2 := by positivity
  have gg : ∀ᶠ w in 𝓝 z, w ∈ S ∧ ∀ i, |delta i f w-delta i f z| < ε/2 := by
    refine Filter.Eventually.and (hs.mem_nhds hz) ?_
    apply eventually_all.mpr
    intro i
    exact (hc i).tendsto.eventually (Metric.ball_mem_nhds _ ep)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp gg
  filter_upwards [Metric.ball_mem_nhds z hδ] with y hyy
  have yy : Local.box y z δ := (Local.box_iff hδ).mpr hyy
  let mid := Function.update z 0 (y 0)
  have imid : Local.box mid z δ := by
    intro i
    fin_cases i
    · simpa [mid] using yy 0
    simpa [mid] using hδ
  have line {w : Space 2} (hw : Local.box w z δ) (i : Fin 2) (a : ℝ) (ha : a ∈ Metric.ball (z i) δ) :
      |f (Function.update w i a)-f w-delta i f z*(a-w i)| ≤ (ε/2)*|a-w i| := by
    let g := fun s => f (Function.update w i s)
    let d := fun s => delta i f (Function.update w i s)
    have good (s) (hs : s ∈ Metric.ball (z i) δ) : Function.update w i s ∈ S ∧
      ∀ k, |delta k f (Function.update w i s) - delta k f z| < ε/2 := by
      apply hball
      apply (Local.box_iff hδ).mp
      intro j
      by_cases e : j = i
      · subst j;simpa using hs
      simpa [Function.update_of_ne e] using hw j
    have D (s) (hs : s ∈ Metric.ball (z i) δ) : HasDerivAt g (d s) s := by
      have H := (hd _ (good s hs).1 i).hasDerivAt
      simpa only [delta,Function.update_idem,Function.update_self,g,d] using H
    have H := centered_line (c := delta i f z) (E := ε/2) (convex_ball (z i) δ) (hw i) ha D
      (fun s hs => ((good s hs).2 i).le)
    simpa only [g,Function.update_eq_self] using H
  have zz : Local.box z z δ := fun i => by simp [hδ]
  have l := line zz 0 (y 0) (yy 0)
  have r := line imid 1 (y 1) (yy 1)
  have em : Function.update mid 1 (y 1) = y := by funext i;fin_cases i <;> simp [mid]
  have em1 : mid 1 = z 1 := by simp [mid]
  rw [em,em1] at r
  change |f mid - f z - delta 0 f z * (y 0-z 0)| ≤ _ at l
  change |f y-f z-grad f z (y-z)| ≤ ε*‖y-z‖
  simp only [grad,Fin.sum_univ_two,add_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Pi.sub_apply]
  have e : f y-f z-(delta 0 f z*(y 0-z 0)+delta 1 f z*(y 1-z 1)) =
      (f y-f mid-delta 1 f z*(y 1-z 1))+(f mid-f z-delta 0 f z*(y 0-z 0)) := by ring
  rw [e]
  apply (abs_add_le ..).trans
  have hn (i : Fin 2) : |y i-z i| ≤ ‖y-z‖ := by simpa using norm_le_pi_norm (y-z) i
  linarith [mul_le_mul_of_nonneg_left (hn 0) ep.le,mul_le_mul_of_nonneg_left (hn 1) ep.le]
end EAC.ResultI.Count.HP.Uniform.Generic14
end
