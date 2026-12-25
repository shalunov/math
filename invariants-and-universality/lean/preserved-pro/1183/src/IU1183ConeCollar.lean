module
public import IU1183Cone
@[expose] public section
open Function Set Topology Filter
open scoped Cardinal lp ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1300000

open Metric
namespace Cone
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Positive (E : Type v) [NormedAddCommGroup E] :=
  {q : MetricCone E // 0 < q.val.1}

omit [NormedSpace ℝ E] in
theorem norm_lt_height (q : Positive E) : ‖q.val.val.2‖ < q.val.val.1 := by
  rcases q.val.property.2 with h|h
  · exact h
  · rw [h,norm_zero]
    exact q.property

def normalized (q : Positive E) : ball (0:E) 1 :=
  ⟨q.val.val.1⁻¹ • q.val.val.2,by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr q.property).le,
      inv_mul_lt_iff₀ q.property,mul_one]
    exact norm_lt_height q⟩

def collar (q : Positive E) : Ici (0:ℝ) × E :=
  (⟨q.val.val.1⁻¹ - 1,sub_nonneg.mpr ((one_le_inv₀ q.property).mpr q.val.property.1.2)⟩,
    Homeomorph.unitBall.symm (normalized q))

theorem depth_pos (s : Ici (0:ℝ)) : 0 < s.val+1 :=
  add_pos_of_nonneg_of_pos s.property zero_lt_one

def uncollar (p : Ici (0:ℝ) × E) : Positive E :=
  ⟨⟨((p.1.val+1)⁻¹,(p.1.val+1)⁻¹ • (Homeomorph.unitBall p.2).val),by
    have hp := inv_pos.mpr (depth_pos p.1)
    refine ⟨⟨hp.le,(inv_le_one₀ (depth_pos p.1)).mpr ?_⟩,Or.inl ?_⟩
    · exact le_add_of_nonneg_left p.1.property
    · change ‖(p.1.val+1)⁻¹ • (Homeomorph.unitBall p.2).val‖ < (p.1.val+1)⁻¹
      rw [norm_smul,Real.norm_of_nonneg hp.le]
      exact mul_lt_of_lt_one_right hp (mem_ball_zero_iff.mp (Homeomorph.unitBall p.2).property)⟩,
    inv_pos.mpr (depth_pos p.1)⟩

theorem uncollar_collar (q : Positive E) : uncollar (collar q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change (q.val.val.1⁻¹ - 1 + 1)⁻¹ = q.val.val.1
    rw [sub_add_cancel,inv_inv]
  · change (q.val.val.1⁻¹ - 1 + 1)⁻¹ •
      (Homeomorph.unitBall (Homeomorph.unitBall.symm (normalized q))).val = q.val.val.2
    rw [sub_add_cancel,inv_inv,Homeomorph.apply_symm_apply]
    exact smul_inv_smul₀ q.property.ne' _

theorem collar_uncollar (p : Ici (0:ℝ) × E) : collar (uncollar p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    change ((p.1.val + 1)⁻¹)⁻¹ - 1 = p.1.val
    rw [inv_inv,add_sub_cancel_right]
  · have he : normalized (uncollar p) = Homeomorph.unitBall p.2 := by
      apply Subtype.ext
      change ((p.1.val+1)⁻¹)⁻¹ • ((p.1.val+1)⁻¹ • (Homeomorph.unitBall p.2).val) = _
      exact inv_smul_smul₀ (inv_pos.mpr (depth_pos p.1)).ne' _
    change Homeomorph.unitBall.symm (normalized (uncollar p)) = p.2
    rw [he,Homeomorph.symm_apply_apply]

theorem continuous_collar : Continuous (collar (E:=E)) := by
  have hc : Continuous (fun q : Positive E => q.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hi := hc.fst.inv₀ (fun q => q.property.ne')
  exact ((hi.sub continuous_const).subtype_mk _).prodMk
    (Homeomorph.unitBall.symm.continuous.comp ((hi.smul hc.snd).subtype_mk _))

theorem continuous_uncollar : Continuous (uncollar (E:=E)) := by
  have hc : Continuous (fun p : Ici (0:ℝ) × E => (p.1.val + 1)⁻¹) :=
    ((continuous_subtype_val.comp continuous_fst).add continuous_const).inv₀
      (fun p => (depth_pos p.1).ne')
  exact ((hc.prodMk (hc.smul
    (continuous_subtype_val.comp (Homeomorph.unitBall.continuous.comp continuous_snd)))).subtype_mk
      _).subtype_mk _

end Cone

/-- The positive part of the exact bounded metric cone is a collar.
The upper rim has depth zero and approaching the vertex means escaping
to infinite depth, independently of the Hilbert coordinate. -/
theorem positive_cone (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ T : {q : MetricCone E // 0 < q.val.1} ≃ₜ (Set.Ici (0:ℝ) × E),
    (∀ h, T ⟨Cone.rim h,zero_lt_one⟩ = (⟨0,le_rfl⟩,h)) ∧
      ∀ q, (T q).1.val = q.val.val.1⁻¹ - 1 := by
  refine ⟨⟨⟨Cone.collar,Cone.uncollar,Cone.uncollar_collar,Cone.collar_uncollar⟩,
    Cone.continuous_collar,Cone.continuous_uncollar⟩,fun h => ?_,fun q => rfl⟩
  change Cone.collar ⟨Cone.rim h,zero_lt_one⟩ = _
  apply Prod.ext
  · exact Subtype.ext (show (1:ℝ)⁻¹ - 1 = 0 by norm_num)
  · have he : Cone.normalized ⟨Cone.rim h,zero_lt_one⟩ = Homeomorph.unitBall h := by
      apply Subtype.ext
      change (1:ℝ)⁻¹ • (Homeomorph.unitBall h).val = _
      rw [inv_one,one_smul]
    change Homeomorph.unitBall.symm (Cone.normalized ⟨Cone.rim h,zero_lt_one⟩) = h
    rw [he,Homeomorph.symm_apply_apply]

#print axioms positive_cone
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

