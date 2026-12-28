import IUA41Angle

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace IUA41

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I J : Type} [AddCommGroup I] [AddCommGroup J] [Fintype I] [Fintype J]

variable {K : Type} [AddCommGroup K] [Fintype K]

namespace Gap

/-- A positive self-adjoint operator with D² ≥ D/4 has a closed gap
above its kernel.  Use the inequality on its range and then its closure. -/
theorem close_to_kernel [CompleteSpace E] (D : E →L[ℝ] E)
    (symm : ∀ x y, ⟪D x,y⟫ = ⟪x,D y⟫) (pos : ∀ x, 0 ≤ ⟪x, D x⟫)
    (bound : ∀ x, ⟪x, D x⟫ ≤ 4 * ‖D x‖^2) (v : E) :
    ∃ u, D u = 0 ∧ ‖v-u‖^2 ≤ 4 * ⟪v,D v⟫ := by
  let W := D.toLinearMap.range.topologicalClosure
  have inW (x : E) : D x ∈ W := Submodule.le_topologicalClosure _ ⟨x,rfl⟩
  have gap : ∀ y ∈ W, ‖y‖^2 ≤ 4 * ⟪y, D y⟫ := by
    have closed : IsClosed {y | ‖y‖^2 ≤ 4 * ⟪y, D y⟫} :=
      isClosed_le (continuous_norm.pow 2) (continuous_const.mul (continuous_id.inner D.continuous))
    apply fun y hy => show y ∈ {y | ‖y‖^2 ≤ 4 * ⟪y,D y⟫} from
      closure_minimal (s := (D.toLinearMap.range : Set E)) ?_ closed hy
    rintro _ ⟨x,rfl⟩
    change ‖D x‖^2 ≤ 4 * ⟪D x,D (D x)⟫
    have h := pos (D x - (1/4 : ℝ) • x)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      ← symm x (D x), real_inner_self_eq_norm_sq] at h
    linarith only [h, bound x]
  let : CompleteSpace W := D.toLinearMap.range.isClosed_topologicalClosure.completeSpace_coe
  let w := W.starProjection v
  have hw : w ∈ W := W.starProjection_apply_mem v
  have ortho (x : E) : ⟪D x,v-w⟫ = 0 :=
    (W.mem_orthogonal _).mp (W.sub_starProjection_mem_orthogonal v) _ (inW x)
  have ker : D (v-w) = 0 := by
    have e := ortho (D (v-w))
    rw [symm] at e
    exact inner_self_eq_zero.mp e
  refine ⟨v-w, ker, ?_⟩
  rw [sub_sub_cancel]
  have he : D v = D w := sub_eq_zero.mp (map_sub D v w ▸ ker)
  have hv := ortho v
  rw [inner_sub_right, real_inner_comm v (D v), real_inner_comm w (D v)] at hv
  rw [sub_eq_zero.mp hv, he]
  exact gap w hw

variable (A : Flips I E) (B : Flips J E) (C : Flips K E)

def laplacian : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E - A.avg) +
    (ContinuousLinearMap.id ℝ E - B.avg) + (ContinuousLinearMap.id ℝ E - C.avg)

theorem lap_apply (x : E) : laplacian A B C x =
    (x - A.avg x) + (x - B.avg x) + (x - C.avg x) := rfl

theorem energy (x : E) : ⟪x, laplacian A B C x⟫ =
    ‖x - A.avg x‖^2 + ‖x - B.avg x‖^2 + ‖x - C.avg x‖^2 := by
  rw [lap_apply, inner_add_right, inner_add_right, A.residual, B.residual, C.residual]

theorem lap_symm (x y : E) :
    ⟪laplacian A B C x, y⟫ = ⟪x, laplacian A B C y⟫ := by
  simp only [lap_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    A.symm, B.symm, C.symm]

theorem lap_gap (x : E)
    (ab : 5 * (‖x - A.avg x‖^2 + ‖x - B.avg x‖^2) ≤
        8 * ‖(x - A.avg x) + (x - B.avg x)‖^2)
    (bc : 5 * (‖x - B.avg x‖^2 + ‖x - C.avg x‖^2) ≤
        8 * ‖(x - B.avg x) + (x - C.avg x)‖^2)
    (ac : 5 * (‖x - A.avg x‖^2 + ‖x - C.avg x‖^2) ≤
        8 * ‖(x - A.avg x) + (x - C.avg x)‖^2) :
    ⟪x, laplacian A B C x⟫ ≤ 4 * ‖laplacian A B C x‖^2 := by
  rw [energy, lap_apply]
  simp only [norm_add_sq_real, inner_add_left] at ab bc ac ⊢
  linarith only [ab,bc,ac]


/-- The finite-generator version of property (T) used here.  Each pair
has the stated central commutator calculation.  Common invariants are
obtained by orthogonal projection with a quantitative displacement bound. -/
theorem fixed_near [CompleteSpace E] (ab : Link A B) (bc : Link B C) (ac : Link A C)
    (v : E) :
    ∃ w, (∀ i, A.op i w = w) ∧ (∀ j, B.op j w = w) ∧ (∀ k, C.op k w = w) ∧
      ‖v - w‖^2 ≤ 4 * (‖v - A.avg v‖^2 + ‖v - B.avg v‖^2 + ‖v - C.avg v‖^2) := by
  obtain ⟨w,hw,h⟩ := close_to_kernel (laplacian A B C) (lap_symm A B C)
    (fun x => by rw [energy]; positivity)
    (fun x => lap_gap A B C x (ab.pair x) (bc.pair x) (ac.pair x)) v
  have e := energy A B C w
  rw [hw, inner_zero_right] at e
  have z : ‖w - A.avg w‖^2 = 0 ∧ ‖w - B.avg w‖^2 = 0 ∧ ‖w - C.avg w‖^2 = 0 := by
    constructor
    · linarith only [e, sq_nonneg ‖w - A.avg w‖, sq_nonneg ‖w - B.avg w‖, sq_nonneg ‖w - C.avg w‖]
    constructor <;> linarith only [e, sq_nonneg ‖w - A.avg w‖, sq_nonneg ‖w - B.avg w‖, sq_nonneg ‖w - C.avg w‖]
  simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at z
  rw [energy] at h
  refine ⟨w, fun i => ?_, fun j => ?_, fun k => ?_, h⟩
  · rw [z.1, A.fixed]
  · rw [z.2.1, B.fixed]
  · rw [z.2.2, C.fixed]

theorem approx [CompleteSpace E] (ab : Link A B) (bc : Link B C) (ac : Link A C)
    (v : ℕ → E)
    (ha : ∀ i, Tendsto (fun n => A.op i (v n) - v n) atTop (𝓝 0))
    (hb : ∀ j, Tendsto (fun n => B.op j (v n) - v n) atTop (𝓝 0))
    (hc : ∀ k, Tendsto (fun n => C.op k (v n) - v n) atTop (𝓝 0)) :
    ∃ w : ℕ → E, (∀ n i, A.op i (w n) = w n) ∧ (∀ n j, B.op j (w n) = w n) ∧
      (∀ n k, C.op k (w n) = w n) ∧ Tendsto (fun n => ‖v n - w n‖) atTop (𝓝 0) := by
  choose w h₁ h₂ h₃ h₄ using fun n => fixed_near A B C ab bc ac (v n)
  refine ⟨w,h₁,h₂,h₃,?_⟩
  have hm := ((((A.tendsto_avg ha).norm.pow 2).add ((B.tendsto_avg hb).norm.pow 2)).add
    ((C.tendsto_avg hc).norm.pow 2)).const_mul (4 : ℝ)
  have h : Tendsto (fun n => ‖v n - w n‖ ^ 2) atTop (𝓝 0) := by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero] at hm
    apply squeeze_zero (fun _ => sq_nonneg _) _ hm
    intro n
    simpa only [norm_sub_rev (A.avg _), norm_sub_rev (B.avg _), norm_sub_rev (C.avg _)]
      using h₄ n
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

end Gap
end IUA41
