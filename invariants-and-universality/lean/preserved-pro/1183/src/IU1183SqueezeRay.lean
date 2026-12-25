module
public import IU1183SqueezeHeight
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Squeeze
set_option maxHeartbeats 1200000
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

/-- Unit ball coordinates on each ray. Value zero is used at the vertex. -/
def ray (q : MetricCone E) := q.val.1⁻¹ • q.val.2

theorem ray_lt (q : MetricCone E) : ‖ray q‖ < 1 := by
  rcases q.2.2 with h | h
  · have hp := lt_of_le_of_lt (norm_nonneg _) h
    rw [ray,norm_smul_of_nonneg (inv_pos.mpr hp).le,inv_mul_lt_iff₀ hp,mul_one]
    exact h
  · simp [ray,h]

theorem ray_rec (q : MetricCone E) : q.val.1 • ray q = q.val.2 := by
  rcases q.2.2 with h | h
  · exact smul_inv_smul₀ (lt_of_le_of_lt (norm_nonneg _) h).ne' _
  · simp [ray,h]

def point (q : MetricCone E) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : MetricCone E :=
  ⟨(t,t • ray q),ht,by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (show t • ray q = 0 by rw [← h,zero_smul])
    · exact Or.inl (show ‖t • ray q‖ < t by
        rw [norm_smul_of_nonneg h.le]
        exact mul_lt_of_lt_one_right h (ray_lt q))⟩

theorem ray_point (q : MetricCone E) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : 0 < q.val.1 → 0 < t) : ray (point q t ht) = ray q := by
  change t⁻¹ • t • ray q = ray q
  rcases q.2.1.1.eq_or_lt with h | h
  · have e : ray q = 0 := by rw [ray,← h,inv_zero,zero_smul]
    rw [e,smul_zero,smul_zero]
  exact inv_smul_smul₀ (hp h).ne' _

theorem point_eq {q : MetricCone E} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (he : t = q.val.1) : point q t ht = q := by
  apply Subtype.ext
  exact Prod.ext he (show t • ray q = q.val.2 by rw [he,ray_rec])

theorem point_point {q : MetricCone E} {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hp : 0 < q.val.1 → 0 < t)
    (he : s = q.val.1) : point (point q t ht) s hs = q := by
  apply Subtype.ext
  refine Prod.ext he ?_
  change s • ray (point q t ht) = q.val.2
  rw [ray_point _ _ _ hp,he,ray_rec]

def ceiling (q : MetricCone E) := point q 1 ⟨zero_le_one,le_rfl⟩

theorem ceiling_point (q : MetricCone E) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : 0 < q.val.1 → 0 < t) : ceiling (point q t ht) = ceiling q := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact congrArg (fun w => (1:ℝ) • w) (ray_point q t ht hp)

theorem ceiling_dist (q : MetricCone E) : dist (ceiling q) q = 1 - q.val.1 := by
  change dist ((1:ℝ),(1:ℝ) • ray q) q.val = _
  rw [Prod.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr q.2.1.2),max_eq_left]
  change dist ((1:ℝ) • ray q) q.val.2 ≤ _
  rw [← ray_rec q,dist_eq_norm,← sub_smul,norm_smul_of_nonneg (sub_nonneg.mpr q.2.1.2)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr q.2.1.2) (ray_lt q).le

theorem ceiling_rim (q : MetricCone E) : ∃ w : E, ceiling q = Cone.rim w := by
  let v : ball (0:E) 1 := ⟨ray q,mem_ball_zero_iff.mpr (ray_lt q)⟩
  refine ⟨Homeomorph.unitBall.symm v,Subtype.ext (Prod.ext rfl ?_)⟩
  change (1:ℝ) • ray q = (Homeomorph.unitBall (Homeomorph.unitBall.symm v)).val
  rw [Homeomorph.apply_symm_apply,one_smul]

theorem continuousAt_ray (p : Y × MetricCone E) (hp : 0 < p.2.val.1) :
    ContinuousAt (fun z : Y × MetricCone E => ray z.2) p := by
  have c : Continuous (fun z : Y × MetricCone E => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (c.fst.continuousAt.inv₀ hp.ne').smul c.snd.continuousAt

theorem continuousAt_ceiling (p : Y × MetricCone E) (hp : 0 < p.2.val.1) :
    ContinuousAt (fun z : Y × MetricCone E => (z.1,ceiling z.2)) p := by
  refine continuousAt_fst.prodMk ?_
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  exact continuousAt_const.prodMk (continuousAt_const.smul (continuousAt_ray p hp))

/-- Away from the vertex continuity holds in the angular chart. At the
vertex only a continuous upper bound for the new height is needed. -/
theorem continuous_point (t : Y × MetricCone E → ℝ) (ht : ∀ p, t p ∈ Icc (0:ℝ) 1)
    (hc : ∀ p, 0 < p.2.val.1 → ContinuousAt t p)
    (b : Y × MetricCone E → ℝ) (hb : Continuous b) (h : ∀ p, t p ≤ b p)
    (h0 : ∀ p, p.2.val.1 = 0 → b p = 0) :
    Continuous (fun p => (p.1,point p.2 (t p) (ht p))) := by
  refine continuous_fst.prodMk (continuous_iff_continuousAt.mpr fun p => ?_)
  rcases p.2.2.1.1.eq_or_lt with hp | hp
  · let f (z : Y × MetricCone E) := point z.2 (t z) (ht z)
    have he (z) : dist (f z).val (0,0) = t z := Cone.vertex_dist _
    have hz := h0 p hp.symm
    have ez : (f p).val = (0,0) :=
      dist_eq_zero.mp ((he p).trans (le_antisymm ((h p).trans_eq hz) (ht p).1))
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    change Tendsto (fun z => (f z).val) (𝓝 p) (𝓝 (f p).val)
    rw [ez,tendsto_iff_dist_tendsto_zero]
    simp only [he]
    have lim := hb.tendsto p
    rw [hz] at lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun z => (ht z).1) h
  · apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (hc p hp).prodMk ((hc p hp).smul (continuousAt_ray p hp))

#print axioms point_point
#print axioms ceiling_dist
#print axioms continuous_point
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Squeeze
end

