import IU862NativeJoinedRoster

/-! The finite clopen rectangle is integrated on the already
constructed row/tail product. The countable-cut scaling below
is the continuity extension from its finite partial sums. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7300

theorem countable_cut_sum_scale {G H L : M.obj}
    (g : Maps M M.omega (NumberCuts M) G) (h : Maps M M.omega (NumberCuts M) H)
    (c : M.mem L (NumberCuts M))
    (w : ∀ i : N M, read M H i.v = CutMul M L (read M G i.v)) :
    CountableCutSum M H = CutMul M L (CountableCutSum M G) := by
  have e (n : N M) : SumTo M H n = CutMul M L (SumTo M G n) := by
    apply D.ind (r:=fun k => SumTo M H k = CutMul M L (SumTo M G k)) _ _ _ n
    · let j := Num.norm (V.root M)
      exact (vSumTo (V.const H) j).eq (vCutOp true (V.const L) (vSumTo (V.const G) j))
    · rw [sumTo_zero g,sumTo_zero h,cut_mul_zero c]
    · intro i ih
      rw [sumTo_succ h,sumTo_succ g,ih,w,cut_left_distrib c (sumTo_mem g i) (g.2 _ i.ok)]
  apply numerical_cut_ext (countableCutSum_mem h) (cutMul_mem c (countableCutSum_mem g))
  intro q
  rw [cutMul_has c (countableCutSum_mem g)]
  constructor
  · intro Hq
    obtain ⟨n,hn⟩ := (countableCutSum_has H _).mp Hq
    rw [e] at hn
    obtain ⟨a,b,la,gb,lt⟩ := (cutMul_has c (sumTo_mem g n) q).mp hn
    exact ⟨a,b,la,(countableCutSum_has G _).mpr ⟨n,gb⟩,lt⟩
  · rintro ⟨a,b,la,gb,lt⟩
    obtain ⟨n,hn⟩ := (countableCutSum_has G _).mp gb
    apply (countableCutSum_has H _).mpr
    refine ⟨n,?_⟩
    rw [e]
    exact (cutMul_has c (sumTo_mem g n) q).mpr ⟨a,b,la,hn,lt⟩

theorem measured_clopen_physical_rectangle {laws D : M.obj}
    (μ : CodedRowProbabilities M (ActualBorel M) laws) (ad : AD M)
    (head : BorelProbability M (read M laws (0 : N M).v)) (n : N M) (x : Real M)
    (d : M.sub D (IU882.C M)) (loc : TapeLocal M D (TailDepth (S n))) :
    read M (ActualMeasure M (ProductClopen M laws)) (PhysicalRectangle M D (HeadDepth (S n)) x) =
    CutMul M (read M (read M laws (0 : N M).v) (TapeCylinder M (HeadDepth (S n)) x))
      (read M (ActualMeasure M (ProductClopen M (ShiftLawBank M laws 1))) D) := by
  let F := LabelRoster M D (TailDepth (S n))
  let G := JoinedRoster M D (S n) x
  let p := read M (read M laws (0 : N M).v) (TapeCylinder M (HeadDepth (S n)) x)
  let a := ActualMeasure M (ProductClopen M laws)
  let b := ActualMeasure M (ProductClopen M (ShiftLawBank M laws 1))
  have pa : BorelProbability M a := (actual_borel_product_probability ad μ).1
  have pb : BorelProbability M b := (actual_borel_product_probability ad (shifted_row_probabilities μ 1)).1
  have gb : Maps M M.omega (ActualBorel M) G := joined_roster_borel D (S n) x
  have fb : Maps M M.omega (ActualBorel M) F := labelRoster_borel D _
  have pc : M.mem p (NumberCuts M) := head.1.2 _ (μ.has_cyl _ _)
  have l : ∀ j : N M, read M (Values M a G) j.v = CutMul M p (read M (Values M b F) j.v) := by
    intro j
    rw [values_read,values_read]
    change read M a (read M (JoinedRoster M D (S n) x) j.v) =
      CutMul M p (read M b (read M (LabelRoster M D (TailDepth (S n))) j.v))
    rw [joinedRoster_read,labelRoster_read,LabelCylinder]
    split
    · rw [physicalRectangle_eq_cyl]
      have f := measured_tape_cylinder_head_tail μ head ad n (HeadTailInterleave x (WordTape j))
      rwa [firstRowInterleave,tailRowInterleave] at f
    · rw [physicalRectangle_empty,pa.2.1,pb.2.1,cut_mul_zero pc]
  calc
    _ = CountableCutSum M (Values M a G) := by
      have h := pa.2.2.2 G gb (joined_roster_disjoint D (S n) x)
      rwa [joined_roster_union (S n) x d loc] at h
    _ = CutMul M p (CountableCutSum M (Values M b F)) :=
      countable_cut_sum_scale (probability_values_maps pb fb) (probability_values_maps pa gb) pc l
    _ = _ := congrArg (CutMul M p) (labelRoster_probability pb d loc).symm

end IU862.Native.Arithmetic
end
