module
public import ImageTwo14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Uniform.Tame14
open Geo SurfaceCount Generic14 SurfaceSigns
variable {n : ℕ}

/-- Coordinatewise differentiability with continuous partials on an open
neighbourhood gives the actual Fréchet derivative in every finite dimension. -/
theorem full_gradient {S : Set (Space n)} (hs : IsOpen S) {f : Space n → ℝ} {z : Space n}
    (hz : z ∈ S)
    (hd : ∀ w ∈ S, ∀ i : Fin n, DifferentiableAt ℝ (fun t => f (Function.update w i t)) (w i))
    (hc : ∀ i : Fin n, ContinuousAt (delta i f) z) : HasFDerivAt f (grad f z) z := by
  classical
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  let η := ε / ((n:ℝ) + 1)
  have ep : 0 < η := by dsimp [η];positivity
  have gg : ∀ᶠ w in 𝓝 z, w ∈ S ∧ ∀ i, |delta i f w-delta i f z| < η := by
    refine Filter.Eventually.and (hs.mem_nhds hz) ?_
    exact eventually_all.mpr fun i => (hc i).tendsto.eventually (Metric.ball_mem_nhds _ ep)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp gg
  filter_upwards [Metric.ball_mem_nhds z hδ] with y hyy
  have yy : Local.box y z δ := (Local.box_iff hδ).mpr hyy
  have line {w : Space n} (hw : Local.box w z δ) (i : Fin n) (a : ℝ) (ha : a ∈ Metric.ball (z i) δ) :
      |f (Function.update w i a)-f w-delta i f z*(a-w i)| ≤ (η)*|a-w i| := by
    let g := fun s => f (Function.update w i s)
    let d := fun s => delta i f (Function.update w i s)
    have good (s) (hs : s ∈ Metric.ball (z i) δ) : Function.update w i s ∈ S ∧
      ∀ k, |delta k f (Function.update w i s) - delta k f z| < η := by
      apply hball
      apply (Local.box_iff hδ).mp
      intro j
      by_cases e : j = i
      · subst j;simpa using hs
      simpa [Function.update_of_ne e] using hw j
    have D (s) (hs : s ∈ Metric.ball (z i) δ) : HasDerivAt g (d s) s := by
      have H := (hd _ (good s hs).1 i).hasDerivAt
      simpa only [delta,Function.update_idem,Function.update_self,g,d] using H
    have H := centered_line (c := delta i f z) (E := η) (convex_ball (z i) δ) (hw i) ha D
      (fun s hs => ((good s hs).2 i).le)
    simpa only [g,Function.update_eq_self] using H
  let w (A : Finset (Fin n)) (i : Fin n) : ℝ := if i∈A then y i else z i
  have inside (A) : Local.box (w A) z δ := by
    intro i;by_cases h : i∈A
    · simpa [w,h] using yy i
    simpa [w,h] using hδ
  let term (i : Fin n) := delta i f z * (y i - z i)
  have telescope (A : Finset (Fin n)) :
      |f (w A) - f z - ∑ i ∈ A, term i| ≤ (A.card:ℝ)*η*‖y-z‖ := by
    induction A using Finset.induction_on with
    | empty => simp [w]
    | @insert i A hi ih =>
      have eqw : w (insert i A) = Function.update (w A) i (y i) := by
        funext j
        by_cases h : j = i
        · subst j;simp [w]
        simp [w,h]
      have ewi : w A i = z i := by simp [w,hi]
      have hi' := line (inside A) i (y i) (yy i)
      rw [← eqw,ewi] at hi'
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      have eq' : f (w (insert i A))-f z-(term i + ∑ j ∈ A, term j) =
          (f (w (insert i A))-f (w A)-term i)+(f (w A)-f z-∑ j ∈ A, term j) := by ring
      rw [eq']
      apply (abs_add_le ..).trans
      have hN : |y i-z i| ≤ ‖y-z‖ := by simpa using norm_le_pi_norm (y-z) i
      have hΔ : |f (w (insert i A))-f (w A)-term i| ≤ η*‖y-z‖ :=
        hi'.trans (mul_le_mul_of_nonneg_left hN ep.le)
      linarith
  have last := telescope Finset.univ
  have ew : w Finset.univ = y := by funext i;simp [w]
  rw [ew,Finset.card_univ,Fintype.card_fin] at last
  change |f y-f z-grad f z (y-z)| ≤ ε*‖y-z‖
  simp only [grad,sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,Pi.sub_apply]
  apply last.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold η
  have hp : 0 < (n:ℝ)+1 := by positivity
  field_simp
  linarith
end EAC.ResultI.Count.HP.Uniform.Tame14
end
