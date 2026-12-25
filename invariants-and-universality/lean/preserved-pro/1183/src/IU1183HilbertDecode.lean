module
public import IU1183HilbertMarked
public import IU1183StrongZ
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
open scoped Cardinal lp ENNReal Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 1600000
universe u v
namespace HilbertApprox

variable {D : Type v} [TopologicalSpace D]
  {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Normalize a late coordinate. The positive lower clamp at every
ambient point keeps the decoder continuous away from the coded set. -/
private def decode (a : Blocks H → ℝ) (j : ℕ) (z : Blocks H) : H :=
  (max (a z / 2 * (1/2:ℝ)^j) ‖z j‖)⁻¹ • z j

omit [CompleteSpace H] in
private theorem continuous_decode {a : Blocks H → ℝ} (ca : Continuous a) (pa : ∀ z, 0 < a z)
    (j : ℕ) : Continuous (decode a j) := by
  have pos (z : Blocks H) : 0 < max (a z / 2 * (1/2:ℝ)^j) ‖z j‖ :=
    lt_of_lt_of_le (by have := pa z; positivity) (le_max_left _ _)
  exact ((((ca.div_const 2).mul continuous_const).max (eval_cont j).norm).inv₀
    (fun z => (pos z).ne')).smul (eval_cont j)

omit [CompleteSpace H] in
private theorem decode_eq {a : Blocks H → ℝ} {z : Blocks H} {v : H} (hv : ‖v‖ = 1)
    {s : ℝ} (hs : 0 < s) (hz : a z ≤ 2*s) (h : Marked z v s) (j : ℕ)
    (hj : dist z (trimH j z) < a z / 4) : decode a j z = v := by
  obtain ⟨k,hk⟩ := h
  have hkj : k < j := by
    by_contra! hle
    obtain ⟨c,hc,he⟩ := hk (k+1) (by omega)
    rw [Nat.add_sub_cancel_left,pow_one] at hc
    have hc' : 0 < c := by linarith
    have h' : ‖z (k+1) - trimH j z (k+1)‖ < a z / 4 :=
      (lp.norm_apply_le_norm (by norm_num) (z - trimH j z) (k+1)).trans_lt
        (by rwa [← dist_eq_norm])
    rw [trimH_apply,ite_eq_right (by omega : ¬ k+1 < j),sub_zero,he,
      norm_smul_of_nonneg hc'.le,hv,mul_one] at h'
    linarith
  obtain ⟨c,hc,he⟩ := hk j hkj
  have pc : 0 < c := lt_of_lt_of_le (by positivity) hc
  have lc : a z / 2 * (1/2:ℝ)^j ≤ c := by
    refine le_trans ?_ hc
    exact mul_le_mul (by linarith)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le j k))
      (by positivity) hs.le
  unfold decode
  rw [he,norm_smul_of_nonneg pc.le,hv,mul_one,max_eq_right lc,inv_smul_smul₀ pc.ne']

/-- A fixed late coordinate works on a neighborhood of every point,
including points outside the image. The marker prevents an unbounded
cutoff there. -/
theorem tagged_embedding (b : D → H) (hb : IsClosedEmbedding b) (hu : ∀ x, ‖b x‖ = 1)
    (f : D → Blocks H) (hf : Continuous f) (R : Set (Blocks H × Blocks H))
    (hr : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ g : D → Blocks H, IsClosedEmbedding g ∧ (∀ x, (f x,g x) ∈ R) ∧
      ∀ x, ∀ᶠ j in atTop, ∃ c : ℝ, 0 < c ∧ g x j = c • b x := by
  obtain ⟨a,ca,pa,ha⟩ := scale R hr
  obtain ⟨g,cg,near,hg⟩ := marked_approx b hb.continuous hu f hf a ca pa
  refine ⟨g,?_,fun x => (ha _ _ (near x)).1,?_⟩
  · apply Power.of_local_decoder cg ((slot_iso 0).isClosedEmbedding.comp hb)
    intro y
    have hp : 0 < a y / 4 := by have := pa y; positivity
    obtain ⟨j,hj⟩ := ((trimH_limit y).eventually (ball_mem_nhds _ hp)).exists
    let U := {z : Blocks H | dist z (trimH j z) < a z / 4}
    have ho : IsOpen U := isOpen_lt (continuous_id.dist (trimH_cont j)) (ca.div_const _)
    refine ⟨slot 0 ∘ decode a j,(slot_iso 0).continuous.comp (continuous_decode ca pa j),
      U,ho.mem_nhds (mem_ball'.mp hj),?_⟩
    intro x hx
    exact congrArg (slot 0) (decode_eq (hu x) (pa _) (ha _ _ (near x)).2 (hg x) j hx)
  intro x
  obtain ⟨k,hk⟩ := hg x
  filter_upwards [eventually_gt_atTop k] with j hj
  obtain ⟨c,hc,he⟩ := hk j hj
  have := pa (f x)
  exact ⟨c,lt_of_lt_of_le (by positivity) hc,he⟩

#print axioms tagged_embedding
end HilbertApprox
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
