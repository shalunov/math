import DDNativeActualBoundary
open ToralAbC MeasureTheory Set
set_option warningAsError true
namespace ToralAbC.Nested.DualGauge.Native
theorem single_circle_column (q : Pos) (c : Fin q.val) :
    (volume : Measure Circle) {x | coordinateIndex q x = c} =
      ENNReal.ofReal (1/(q.val : ℝ)) := by
  have hq : (0:ℝ) < q.val := Nat.cast_pos.mpr q.property
  let I := Ioc ((c.val : ℝ)/q.val) (((c.val : ℝ)+1)/q.val)
  have hI : MeasurableSet I := measurableSet_Ioc
  have hsub : I ⊆ Ioc 0 1 := by
    intro x hx
    have hc : (c.val : ℝ)+1 ≤ q.val := by exact_mod_cast c.isLt
    exact ⟨lt_of_le_of_lt (by positivity) hx.1,le_trans hx.2 ((div_le_one hq).mpr hc)⟩
  have hset : {x | coordinateIndex q x = c} = circleCoordinate ⁻¹' I := by
    ext x
    rw [mem_ofPred_eq,coordinateIndex_iff]
    change (_ < _ ∧ _ ≤ _) ↔ _ / _ < _ ∧ _ ≤ _ / _
    rw [div_lt_iff₀ hq,le_div_iff₀ hq]
  rw [hset,circleCoordinate_mp.measure_preimage hI.nullMeasurableSet,Measure.restrict_apply hI,
    inter_eq_left.mpr hsub]
  change volume (Ioc _ _) = _
  rw [Real.volume_Ioc]
  congr 1
  ring
theorem single_torus_column (q : Pos) (c : Fin q.val) :
    area {x : Torus | coordinateIndex q x.1 = c} = ENNReal.ofReal (1/(q.val : ℝ)) := by
  have hset : {x : Torus | coordinateIndex q x.1 = c} =
      {x : Circle | coordinateIndex q x = c} ×ˢ (univ : Set Circle) := by ext x; simp
  rw [hset,area,Measure.prod_prod,single_circle_column,AddCircle.measure_univ]
  simp
theorem selected_columns (q : Pos) (cs : Finset (Fin q.val)) :
    area {x : Torus | coordinateIndex q x.1 ∈ cs} =
      (cs.card : ENNReal)*ENNReal.ofReal (1/(q.val : ℝ)) := by
  let F := fun c : Fin q.val => {x : Torus | coordinateIndex q x.1 = c}
  have hset : {x : Torus | coordinateIndex q x.1 ∈ cs} = ⋃ c ∈ cs, F c := by
    ext x
    simp only [F,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun hx => ⟨_,hx,rfl⟩,fun ⟨c,hc,he⟩ => he ▸ hc⟩
  have hpair : (cs : Set (Fin q.val)).PairwiseDisjoint F := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr (fun x ha hb => hab (ha.symm.trans hb))
  have hmeas (c : Fin q.val) : MeasurableSet (F c) :=
    ((coordinateIndex_measurable q).comp measurable_fst) (measurableSet_singleton c)
  rw [hset,measure_biUnion_finset hpair (fun c _ => hmeas c)]
  simp [F,single_torus_column,nsmul_eq_mul]
theorem selected_physical_columns (T : Trees) (e : Tolerances) (n : ℕ)
    (cs : Finset (Fin (angleAt T e n).q)) :
    area {x : Torus |
      coordinateIndex ⟨(angleAt T e n).q,(angleAt T e n).pos⟩ (physicalChart T e n x).1 ∈ cs} =
      (cs.card : ENNReal)*ENNReal.ofReal (1/((angleAt T e n).q : ℝ)) := by
  let q : Pos := ⟨(angleAt T e n).q,(angleAt T e n).pos⟩
  let S := {x : Torus | coordinateIndex q x.1 ∈ cs}
  have hS : MeasurableSet S := ((coordinateIndex_measurable q).comp measurable_fst)
    (cs.finite_toSet.measurableSet)
  change area (physicalChart T e n ⁻¹' S) = _
  rw [(physicalChart_mp T e n).measure_preimage hS.nullMeasurableSet]
  exact selected_columns q cs
open ToralAbC.Nested.Descent.Shift.Paired.Native Symbolic Decoration
def spacerTime (q l ρ s : ℕ) : ℕ :=
  if s < q-ρ then s else s+(l-1)*q
noncomputable def spacerColumns (T : Trees) (e : Tolerances) (n : ℕ) :
    Finset (Fin (angleAt T e (n+1)).q) :=
  let a := angleAt T e n
  let B := actual T e n
  let l := copies T e n
  let A := angleAt T e (n+1)
  let ι := Fin a.q × Fin (Twist.blocks n a.q) × Fin B.c.val × Fin a.q
  (Finset.univ : Finset ι).image fun ⟨i,d,b,s⟩ =>
    let m := cellBase a.q l i d b + spacerTime a.q l (residue n a i.val d.val) s.val
    ⟨(m*A.p)%A.q, Nat.mod_lt _ A.pos⟩
noncomputable def actualSpacer (T : Trees) (e : Tolerances) (n : ℕ) : Set Torus :=
  {x | coordinateIndex ⟨(angleAt T e (n+1)).q,(angleAt T e (n+1)).pos⟩
    (physicalChart T e (n+1) x).1 ∈ spacerColumns T e n}
theorem actualSpacer_measure_le (T : Trees) (e : Tolerances) (n : ℕ) :
    (area (actualSpacer T e n)).toReal ≤ 1/(copies T e n : ℝ) := by
  let a := angleAt T e n
  let B := actual T e n
  let l := copies T e n
  have hcard : (spacerColumns T e n).card ≤ a.q*(Twist.blocks n a.q*(B.c.val*a.q)) := by
    unfold spacerColumns
    exact (Finset.card_image_le).trans (by simp [a,B,Fintype.card_prod])
  rw [actualSpacer,selected_physical_columns]
  have hq : (0:ℝ) < a.q := Nat.cast_pos.mpr a.pos
  have hk : (0:ℝ) < Twist.blocks n a.q :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) a.pos)
  have hc : (0:ℝ) < B.c.val := Nat.cast_pos.mpr B.c.property
  have hl : (0:ℝ) < l := Nat.cast_pos.mpr ((route T e).ell e n).property
  have hnQ : (0:ℝ) < (angleAt T e (n+1)).q := Nat.cast_pos.mpr (angleAt T e (n+1)).pos
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)]
  have hg : (spacerColumns T e n).card ≤ a.q*(Twist.blocks n a.q*(B.c.val*a.q)) := hcard
  have hrg : ((spacerColumns T e n).card : ℝ) ≤ (a.q : ℝ)*(Twist.blocks n a.q*(B.c.val*a.q)) := by
    exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_right hrg (by positivity)).trans ?_
  apply le_of_eq
  rw [next_q]
  change (a.q : ℝ)*((Twist.blocks n a.q : ℝ)*((B.c.val : ℝ)*a.q)) *
    (1 / (((Twist.blocks n a.q*B.c.val)*l*a.q*a.q : ℕ) : ℝ)) = 1/(l : ℝ)
  push_cast
  field_simp
#print axioms actualSpacer_measure_le
#print axioms selected_physical_columns
end ToralAbC.Nested.DualGauge.Native

