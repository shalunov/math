module
public import IU1183VerticalHomeo
public import IU1183CollapseSpace
@[expose] public section
open Set Function Filter Topology TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
open Squeeze
set_option maxHeartbeats 1200000

/-- Stretch the cone by affine interpolation between the prescribed
small scale and the original scale. Any continuous nondecreasing
choice of parameter on rays, equal to one on the rim, gives a homeomorphism. -/
theorem stretch {Y E : Type*} [MetricSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Y → ℝ) (ca : Continuous a) (pa : ∀ y, 0 < a y) (la : ∀ y, a y ≤ 1) :
    ∃ f : (Y × MetricCone E) × unitInterval → Y × MetricCone E,
      Continuous f ∧ (∀ p s, (f (p,s)).1 = p.1) ∧
      (∀ p s, s.val = 0 → (f (p,s)).2.val.1 ≤ a p.1) ∧
      ∀ b : Y × MetricCone E → unitInterval, Continuous b →
        (∀ p, p.2.val.1 = 1 → (b p).val = 1) →
        (∀ p q, p.1 = q.1 → ray p.2 = ray q.2 → p.2.val.1 ≤ q.2.val.1 →
          (b p).val ≤ (b q).val) →
        ∃ L : (Y × MetricCone E) ≃ₜ (Y × MetricCone E), ∀ p, L p = f (p,b p) := by
  let D := Y × MetricCone E
  let w (x : D × unitInterval) := a x.1.1 + (1 - a x.1.1) * x.2.val
  have cw : Continuous w := (ca.comp continuous_fst.fst).add
    ((continuous_const.sub (ca.comp continuous_fst.fst)).mul
      (continuous_subtype_val.comp continuous_snd))
  have wl (x : D × unitInterval) : a x.1.1 ≤ w x :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (la _)) x.2.property.1)
  have wp (x : D × unitInterval) : 0 < w x := (pa _).trans_le (wl x)
  have wb (x : D × unitInterval) : w x * x.1.2.val.1 ≤ 1 := by
    refine (mul_le_of_le_one_right (wp x).le x.1.2.2.1.2).trans ?_
    have h := mul_le_of_le_one_right (sub_nonneg.mpr (la x.1.1)) x.2.property.2
    unfold w
    linarith
  let f (x : D × unitInterval) := (x.1.1,Collapse.scale x.1.2 (w x) (wp x).le (wb x))
  have cf : Continuous f := by
    refine continuous_fst.fst.prodMk ?_
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    exact cw.smul (continuous_subtype_val.comp continuous_fst.snd)
  refine ⟨f,cf,fun _ _ => rfl,?_,?_⟩
  · intro p s hs
    change (a p.1 + (1 - a p.1) * s.val) * p.2.val.1 ≤ a p.1
    rw [hs,mul_zero,add_zero]
    exact mul_le_of_le_one_right (pa _).le p.2.2.1.2
  intro b cb bo bm
  let t (p : D) := w (p,b p) * p.2.val.1
  have ct : Continuous t := (cw.comp (continuous_id.prodMk cb)).mul
    (continuous_subtype_val.comp continuous_snd).fst
  have bd (p : D) : t p ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (wp _).le p.2.2.1.1,wb _⟩
  have hz (p : D) (hp : p.2.val.1 = 0) : t p = 0 := by
    unfold t
    rw [hp,mul_zero]
  have ho (p : D) (hp : p.2.val.1 = 1) : t p = 1 := by
    change (a p.1 + (1 - a p.1) * (b p).val) * p.2.val.1 = 1
    rw [bo p hp,hp,mul_one,mul_one,add_sub_cancel]
  have inc (p q : D) (he : p.1 = q.1) (hr : ray p.2 = ray q.2)
      (ht : p.2.val.1 < q.2.val.1) : t p < t q := by
    have hw : w (p,b p) ≤ w (q,b q) := by
      change a p.1 + (1 - a p.1) * (b p).val ≤ a q.1 + (1 - a q.1) * (b q).val
      rw [he]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (bm p q he hr ht.le)
        (sub_nonneg.mpr (la _))) _
    exact (mul_lt_mul_of_pos_left ht (wp (p,b p))).trans_le
      (mul_le_mul_of_nonneg_right hw q.2.2.1.1)
  have lo (p : D) : a p.1 * p.2.val.1 ≤ t p :=
    mul_le_mul_of_nonneg_right (wl (p,b p)) p.2.2.1.1
  obtain ⟨L,hL⟩ := reparam t ct bd hz ho inc a ca pa lo
  refine ⟨L,fun p => (hL p).trans ?_⟩
  refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
  change (w (p,b p) * p.2.val.1) • ray p.2 = w (p,b p) • p.2.val.2
  rw [mul_smul,ray_rec]

#check stretch
#print axioms stretch
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
end
