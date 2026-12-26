import IU862NativePhysicalHeadRoster

/-! On each literal head word, the joint cell law and the high-set
cell law have the same row weight. A low cell has its actual tail
mass bounded by the given rational; a high cell has its actual
Boolean weight. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7300

theorem cut_le_of_not_has {B : M.obj} (b : M.mem B (NumberCuts M)) {q : QPos M}
    (h : ¬ cutHas B q) : M.sub B (RationalCut M q) := by
  intro x hx
  have a := ((numerical_cut_spec _).mp b).1 x hx
  have xq : cutHas B (qRead M x) := by rwa [cutHas,qCode_read a]
  rcases q_trichotomy (qRead M x) q with hlt | heq | hgt
  · exact (rationalCut_spec q x).mpr ⟨a,hlt⟩
  · exact (h ((numerical_cut_congr b heq).mp xq)).elim
  · exact (h (numerical_cut_down b xq hgt)).elim

theorem headDepth_mono {a b : N M} (h : a ≤ b) : HeadDepth a ≤ HeadDepth b := by
  exact (total _ _).resolve_right (fun w => ir _ ((headDepth_spec b _).mp
    (tll ((headDepth_spec a _).mpr w) h)))

theorem tailDepth_mono {a b : N M} (h : a ≤ b) : TailDepth a ≤ TailDepth b := by
  exact (total _ _).resolve_right (fun w => ir _ ((tailDepth_spec b _).mp
    (tll ((tailDepth_spec a _).mpr w) h)))

theorem headTail_succ_depth_widen (h t : N M) :
    ∃ n : N M, h ≤ HeadDepth (S n) ∧ t ≤ TailDepth (S n) := by
  obtain ⟨n,l,r⟩ := headTail_depth_widen h t
  have trans_le {x y z : N M} (a : x ≤ y) (b : y ≤ z) : x ≤ z := by
    rcases a with a | a
    · exact a.symm ▸ b
    · rcases b with b | b
      · exact .inr (b ▸ a)
      · exact .inr (IU823FO.trans a b)
  exact ⟨n,trans_le l (headDepth_mono (.inr (next n))),
    trans_le r (tailDepth_mono (.inr (next n)))⟩

theorem physical_head_values {laws E : M.obj} {k : N M}
    (μ : CodedRowProbabilities M (ActualBorel M) laws) (ad : AD M)
    (head : BorelProbability M (read M laws (0 : N M).v))
    (g : GridDecided M E k) (q : QPos M) (n : N M) (kt : GridDepth k ≤ TailDepth (S n)) :
    let h := HeadDepth (S n)
    let a := ActualMeasure M (ProductClopen M laws)
    let row := read M laws (0 : N M).v
    let J := Values M a (PhysicalHeadRoster M E h)
    let W := Values M row (LabelRoster M (IU882.C M) h)
    let H := Values M row (LabelRoster M (HeadHigh M laws E q) h)
    ∀ j : N M, ∃ b i, M.mem b (NumberCuts M) ∧ M.sub b (CutOne M) ∧
      ((i = M.empty ∧ M.sub b (RationalCut M q)) ∨ i = CutOne M) ∧
      read M J j.v = CutMul M (read M W j.v) b ∧
      read M H j.v = CutMul M (read M W j.v) i := by
  dsimp only
  intro j
  let a := ActualMeasure M (ProductClopen M laws)
  let d := ProductClopen M (ShiftLawBank M laws 1)
  let row := read M laws (0 : N M).v
  let h := HeadDepth (S n)
  let x := WordTape j
  let E' := PhysicalSection M E x
  have ac : BorelProbability M a := (actual_borel_product_probability ad μ).1
  have dc : BorelProbability M (ActualMeasure M d) :=
    (actual_borel_product_probability ad (shifted_row_probabilities μ 1)).1
  have xe : InternallyClopen M E' := physicalSection_clopen g x
  have xb : M.mem E' (ActualBorel M) := actualBorel_open ⟨xe.1,tapeLocal_open xe.2.choose_spec⟩
  have loc : TapeLocal M E' (TailDepth (S n)) :=
    tapeLocal_mono (gridTape_local (section_grid_decided g (append_raw_mem (empty_raw_prefix M) x))) kt
  have qx : M.mem x.v (IU882.C M) := (C_spec _).mpr ⟨x,rfl⟩
  let w := read M row (TapeCylinder M h x)
  have wc : M.mem w (NumberCuts M) := head.1.2 _ (μ.has_cyl _ _)
  let b := read M (ActualMeasure M d) E'
  have bc : M.mem b (NumberCuts M) := dc.1.2 _ xb
  have bu : M.sub b (CutOne M) := probability_cut_bounded dc xb
  by_cases v : IU821FO.Level h j
  · have jterm : read M a (PhysicalHeadCell M E h j) = CutMul M w b := by
      rw [PhysicalHeadCell,ite_eq_left v]
      exact measured_clopen_physical_rectangle μ ad head n x xe.1 loc
    have wterm : read M row (LabelCylinder M (IU882.C M) h j) = w := by
      rw [LabelCylinder,ite_eq_left ⟨v,qx⟩]
    have threshold : M.mem x.v (HeadHigh M laws E q) ↔ cutHas b q := by
      rw [headHigh_spec,and_iff_right qx]
      change cutHas (OuterCandidate M d E') q ↔ cutHas (read M (ActualMeasure M d) E') q
      rw [actualMeasure_read d xb]
    by_cases B : cutHas b q
    · refine ⟨b,CutOne M,bc,bu,.inr rfl,?_,?_⟩
      · rw [values_read,values_read,physicalHeadRoster_read,labelRoster_read,wterm]
        exact jterm
      · rw [values_read,values_read,labelRoster_read,labelRoster_read,wterm,cut_mul_one wc,LabelCylinder,
          ite_eq_left ⟨v,threshold.mpr B⟩]
    · refine ⟨b,M.empty,bc,bu,.inl ⟨rfl,cut_le_of_not_has bc B⟩,?_,?_⟩
      · rw [values_read,values_read,physicalHeadRoster_read,labelRoster_read,wterm]
        exact jterm
      · rw [values_read,values_read,labelRoster_read,labelRoster_read,wterm,cut_mul_zero wc,LabelCylinder,
          ite_eq_right (fun z => B (threshold.mp z.2))]
        exact head.2.1
  · have emptyLabel (D : M.obj) : LabelCylinder M D h j = M.empty := by
      unfold LabelCylinder
      exact ite_eq_right (fun z => v z.1)
    refine ⟨M.empty,M.empty,numerical_zero M,fun z hz => (M.empty_spec z hz).elim,
      .inl ⟨rfl,fun z hz => (M.empty_spec z hz).elim⟩,?_,?_⟩
    · rw [values_read,values_read,physicalHeadRoster_read,labelRoster_read,PhysicalHeadCell,ite_eq_right v,
        emptyLabel,head.2.1,ac.2.1,cut_mul_zero (numerical_zero M)]
    · rw [values_read,values_read,labelRoster_read,labelRoster_read,emptyLabel,emptyLabel,
        head.2.1,cut_mul_zero (numerical_zero M)]

end IU862.Native.Arithmetic
end
