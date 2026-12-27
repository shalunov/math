import DDNativePhysicalDecode
open ToralAbC Set MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration Variable ToralAbC.Nested.Descent.Shift
set_option warningAsError true
noncomputable def actualGridAddress (T : Trees) (e : Tolerances) (n : ℕ) (x : Torus) :
    Fin (angleAt T e n).q × Fin (phaseAt T e n).s.val :=
  (coordinateIndex ⟨_, (angleAt T e n).pos⟩ (physicalChart T e n x).1,
    coordinateIndex (phaseAt T e n).s (physicalChart T e n x).2)

theorem actualGridAddress_measurable (T : Trees) (e : Tolerances) (n : ℕ) :
    Measurable (actualGridAddress T e n) := by
  exact ((coordinateIndex_measurable _).comp ((physicalChart_mp T e n).measurable.fst)).prodMk
    ((coordinateIndex_measurable _).comp ((physicalChart_mp T e n).measurable.snd))

theorem physicalGrid_rep (T : Trees) (e : Tolerances) (n : ℕ) (x : Torus) :
    ∃ u v : ℝ, 0 < u ∧ u ≤ 1 ∧ 0 < v ∧ v ≤ 1 ∧
      (((phaseAt T e n).H (cut (bits T) n)).torus
          (πT ⟨(((actualGridAddress T e n x).1.val : ℝ)+u)/(angleAt T e n).q,
            (((actualGridAddress T e n x).2.val : ℝ)+v)/(phaseAt T e n).s.val⟩)) = x := by
  let H := (phaseAt T e n).H (cut (bits T) n)
  let A := angleAt T e n
  let P := (phaseAt T e n).s
  let raw := physicalChart T e n x
  let c := (actualGridAddress T e n x).1
  let r := (actualGridAddress T e n x).2
  let u : ℝ := circleCoordinate raw.1*A.q-c.val
  let v : ℝ := circleCoordinate raw.2*P.val-r.val
  have hu0 := (coordinateIndex_iff ⟨A.q,A.pos⟩ raw.1 c).mp rfl
  have hv0 := (coordinateIndex_iff P raw.2 r).mp rfl
  refine ⟨u,v,sub_pos.mpr hu0.1, sub_le_iff_le_add.mpr (by simpa only [add_comm] using hu0.2),
    sub_pos.mpr hv0.1, sub_le_iff_le_add.mpr (by simpa only [add_comm] using hv0.2),?_⟩
  have hrt : πT ⟨((c.val : ℝ)+u)/A.q,((r.val : ℝ)+v)/P.val⟩ = raw := by
    have hc : ((c.val : ℝ)+u)/A.q = circleCoordinate raw.1 := by
      dsimp only [u]
      field_simp [show (A.q : ℝ) ≠ 0 by exact_mod_cast A.pos.ne']
      ring
    have hr : ((r.val : ℝ)+v)/P.val = circleCoordinate raw.2 := by
      dsimp only [v]
      field_simp [show (P.val : ℝ) ≠ 0 by exact_mod_cast P.property.ne']
      ring
    apply Prod.ext
    · simp only [πT,hc,circleCoordinate,AddCircle.coe_equivIoc]
    · simp only [πT,hr,circleCoordinate,AddCircle.coe_equivIoc]
  change H.torus _ = x
  rw [hrt]
  exact H.torus.apply_symm_apply x

theorem actualGridAddress_decoded_at_stage (T : Trees) (e : Tolerances) (n : ℕ) (x : Torus) :
    decodeCenter T e n (stageItinerary T e (n+2) x) =
      some (- (Decoration.j (angleAt T e (n+2)) (actualGridAddress T e (n+2) x).1.val : ℤ),
        physicalRow T e (n+2) (actualGridAddress T e (n+2) x).2) := by
  obtain ⟨u,v,hu,hu',hv,hv',hx⟩ := physicalGrid_rep T e (n+2) x
  nth_rw 1 [← hx]
  exact decode_stage_grid T e n _ _ u v hu hu' hv hv'
#print axioms actualGridAddress_decoded_at_stage
end ToralAbC.Nested.DualGauge.Native
