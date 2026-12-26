import IU862NativeShiftedSlice
import IU862NativeRationalOuter

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}

theorem numerical_product_assoc {a b c : M.obj} (ha : M.mem a (NumberCuts M))
    (hb : M.mem b (NumberCuts M)) (hc : M.mem c (NumberCuts M)) :
    Apply2 M (CutOperator M true) (Apply2 M (CutOperator M true) a b) c =
      Apply2 M (CutOperator M true) a (Apply2 M (CutOperator M true) b c) := by
  rw [cutOperator_read true ha hb, cutOperator_read true hb hc,
    cutOperator_read true (cutMul_mem ha hb) hc, cutOperator_read true ha (cutMul_mem hb hc)]
  exact cut_mul_assoc ha hb hc

theorem numeric_shifted_row_probabilities {Borel laws : M.obj}
    (μ : CodedRowProbabilities M Borel laws) :
    CodedRowProbabilities M Borel (ShiftedRowLaws M laws) :=
  shiftedRowCylinderMeasures μ

theorem productWeight_head_tail {Borel laws : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (n : N M) (x : Real M) :
    read M (ProductWeight M laws) (M.ordered (S n).v x.v) =
      CutMul M (read M (read M laws (0 : N M).v) (RowEvent M (S n) 0 x))
        (FoldProduct M (NumberCuts M) (CutOne M) (CutOperator M true)
          (TailRowWeights M laws (S n) x) n) := by
  have row := (rowWeights_maps μ (S n) x).2 _ (0 : N M).ok
  rw [rowWeights_read] at row
  have tail := fold_mem (numerical_product M) (tailRowWeights_maps μ (S n) x) n
  unfold ProductWeight
  rw [cylinderWeight_read, prefixWeight_head_tail (numerical_product M)
    numerical_product_assoc μ, cutOperator_read true row tail]

theorem cut_mul_mono_right_slice {A B D : M.obj} (a : M.mem A (NumberCuts M))
    (b : M.mem B (NumberCuts M)) (d : M.mem D (NumberCuts M)) (h : M.sub B D) :
    M.sub (CutMul M A B) (CutMul M A D) := by
  intro q hq
  have eq := qCode_read (((numerical_cut_spec _).mp (cutMul_mem a b)).1 q hq)
  have o : cutHas (CutMul M A B) (qRead M q) := by rwa [cutHas, eq]
  have p : cutHas (CutMul M A D) (qRead M q) := by
    apply (cutMul_has a d _).mpr
    obtain ⟨u,v,hu,hv,e⟩ := (cutMul_has a b _).mp o
    exact ⟨u,v,hu,h _ hv,e⟩
  rwa [cutHas, eq] at p

/-- One exact bad-cell estimate: outside the marked high cells the section
is bounded by k; on a high cell probability is bounded by one. -/
theorem weighted_high_cell {A B K H : M.obj}
    (a : M.mem A (NumberCuts M)) (b : M.mem B (NumberCuts M))
    (k : M.mem K (NumberCuts M)) (p : M.sub B (CutOne M))
    (lowOrHigh : (H = M.empty ∧ M.sub B K) ∨ H = CutOne M) :
    M.sub (CutMul M A B) (CutAdd M (CutMul M A K) (CutMul M A H)) := by
  rcases lowOrHigh with ⟨rfl, low⟩ | rfl
  · rw [cut_mul_zero a, cut_add_zero (cutMul_mem a k)]
    exact cut_mul_mono_right_slice a b k low
  · rw [cut_mul_one a]
    intro q hq
    have qok := qCode_read (((numerical_cut_spec _).mp (cutMul_mem a b)).1 q hq)
    have inA : M.mem q A := by
      rw [← cut_mul_one a]
      exact cut_mul_mono_right_slice a b (cutOne_mem M) p q hq
    have hin : cutHas A (qRead M q) := by rwa [cutHas, qok]
    have hout := (cutAdd_has (cutMul_mem a k) a (qRead M q)).mpr (.inr (.inl hin))
    rwa [cutHas, qok] at hout

theorem numerical_reduce_mono {F G : M.obj}
    (f : Maps M (C M) (NumberCuts M) F) (g : Maps M (C M) (NumberCuts M) G)
    (n : N M) (point : ∀ x, M.mem x (C M) → M.sub (read M F x) (read M G x)) :
    ∀ x, M.mem x (C M) →
      M.sub (read M (Reduce M (NumberCuts M) (CutOperator M false) F n) x)
        (read M (Reduce M (NumberCuts M) (CutOperator M false) G n) x) := by
  let op := numerical_additive M
  let P := fun n : N M => ∀ F G : M.obj,
    Maps M (C M) (NumberCuts M) F → Maps M (C M) (NumberCuts M) G →
    (∀ x, M.mem x (C M) → M.sub (read M F x) (read M G x)) →
    ∀ x, M.mem x (C M) →
      M.sub (read M (Reduce M (NumberCuts M) (CutOperator M false) F n) x)
        (read M (Reduce M (NumberCuts M) (CutOperator M false) G n) x)
  have step : ∀ n, P n := by
    apply D.ind (r := P)
    · unfold P
      apply D.all
      apply D.all
      let f := (V.last (base M)).up
      let g := V.last (base M).up
      let j := (Num.norm (V.root M)).up.up
      apply (dMaps f).imp
      apply (dMaps g).imp
      apply D.imp
      · apply D.all
        let x := V.last (base M).up.up
        exact (x.mem (V.const _)).imp (dSub (f.up.rd x) (g.up.rd x))
      · apply D.all
        let x := V.last (base M).up.up
        exact (x.mem (V.const _)).imp (dSub
          ((vReduce (NumberCuts M) (CutOperator M false) f j).up.rd x)
          ((vReduce (NumberCuts M) (CutOperator M false) g j).up.rd x))
    · intro F G f g point
      rwa [reduce_zero op ((mapSpace_spec _ _ _).mpr f), reduce_zero op ((mapSpace_spec _ _ _).mpr g)]
    · intro n ih F G f g point
      rw [reduce_succ op ((mapSpace_spec _ _ _).mpr f), reduce_succ op ((mapSpace_spec _ _ _).mpr g)]
      apply ih _ _ (merge_maps op f n) (merge_maps op g n)
      intro x hx
      obtain ⟨y,rfl⟩ := (C_spec _).mp hx
      rw [merge_read, merge_read]
      have h₀ : M.mem (ChildTape M y n 0).v (C M) := (C_spec _).mpr ⟨_,rfl⟩
      have h₁ : M.mem (ChildTape M y n 1).v (C M) := (C_spec _).mpr ⟨_,rfl⟩
      rw [cutOperator_read false (f.2 _ h₀) (f.2 _ h₁),
        cutOperator_read false (g.2 _ h₀) (g.2 _ h₁)]
      exact cut_add_mono (f.2 _ h₀) (f.2 _ h₁) (g.2 _ h₀) (g.2 _ h₁)
        (point _ h₀) (point _ h₁)
  exact step n F G f g point

variable {Γ : Type u} {A : Ctx M Γ}

def PointCutScale (M : Model.{u}) (k f : M.obj) :=
  InternalGraph M (C M) (fun x => CutMul M k (read M f x))

theorem pointCutScale_graph (k f : M.obj) :
    GraphOn M (C M) (PointCutScale M k f) (fun x => CutMul M k (read M f x)) :=
  internal_graph_spec (vCutOp true (V.const k) ((V.const f).rd (V.root M)))

theorem pointCutScale_read (k f : M.obj) {x : M.obj} (hx : M.mem x (C M)) :
    read M (PointCutScale M k f) x = CutMul M k (read M f x) :=
  at_read (pointCutScale_graph k f) hx

theorem pointCutScale_maps {k f : M.obj} (hk : M.mem k (NumberCuts M))
    (fmap : Maps M (C M) (NumberCuts M) f) :
    Maps M (C M) (NumberCuts M) (PointCutScale M k f) :=
  maps_of_graph (pointCutScale_graph k f) (fun x hx => cutMul_mem hk (fmap.2 x hx))

theorem vPointCutScale (k : M.obj) {f : Γ → M.obj} (df : V A f) :
    V A (fun t => PointCutScale M k (f t)) := by
  apply V.spec (r := fun t G => GraphOn M (C M) G
    (fun x => CutMul M k (read M (f t) x)))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    let x := V.last A.up.up
    exact (x.mem (V.const _)).and ((V.last A.up).up.eq
      (x.ord (vCutOp true (V.const k) (df.up.up.up.rd x))))
  · exact fun t G => ⟨fun h => M.ext _ _ fun z => (h z).trans (pointCutScale_graph _ _ z).symm,
      by rintro rfl; exact pointCutScale_graph _ _⟩

theorem merge_pointCutScale {k f : M.obj} (hk : M.mem k (NumberCuts M))
    (mf : Maps M (C M) (NumberCuts M) f) (n : N M) :
    MergeAt M (CutOperator M false) (PointCutScale M k f) n =
      PointCutScale M k (MergeAt M (CutOperator M false) f n) := by
  let op := numerical_additive M
  apply maps_eq_at (merge_maps op (pointCutScale_maps hk mf) n)
    (pointCutScale_maps hk (merge_maps op mf n))
  intro x hx
  obtain ⟨y,rfl⟩ := (C_spec _).mp hx
  have h0 : M.mem (ChildTape M y n 0).v (C M) := (C_spec _).mpr ⟨_,rfl⟩
  have h1 : M.mem (ChildTape M y n 1).v (C M) := (C_spec _).mpr ⟨_,rfl⟩
  rw [merge_read, pointCutScale_read _ _ h0, pointCutScale_read _ _ h1,
    pointCutScale_read _ _ hx, merge_read,
    cutOperator_read false (cutMul_mem hk (mf.2 _ h0)) (cutMul_mem hk (mf.2 _ h1)),
    cutOperator_read false (mf.2 _ h0) (mf.2 _ h1)]
  exact (cut_left_distrib hk (mf.2 _ h0) (mf.2 _ h1)).symm

theorem reduce_pointCutScale {k : M.obj} (hk : M.mem k (NumberCuts M)) (n : N M) :
    ∀ f, M.mem f (MapSpace M (C M) (NumberCuts M)) →
      Reduce M (NumberCuts M) (CutOperator M false) (PointCutScale M k f) n =
        PointCutScale M k (Reduce M (NumberCuts M) (CutOperator M false) f n) := by
  let op := numerical_additive M
  apply D.ind (r := fun n => ∀ f, M.mem f (MapSpace M (C M) (NumberCuts M)) →
      Reduce M (NumberCuts M) (CutOperator M false) (PointCutScale M k f) n =
        PointCutScale M k (Reduce M (NumberCuts M) (CutOperator M false) f n)) _ _ _ n
  · apply D.all
    let f := V.last (base M)
    let j := (Num.norm (V.root M)).up
    exact (f.mem (V.const _)).imp
      ((vReduce (NumberCuts M) (CutOperator M false) (vPointCutScale k f) j).eq
        (vPointCutScale k (vReduce (NumberCuts M) (CutOperator M false) f j)))
  · intro f hf
    have mf := (mapSpace_spec _ _ _).mp hf
    rw [reduce_zero op ((mapSpace_spec _ _ _).mpr (pointCutScale_maps hk mf)),
      reduce_zero op hf]
  · intro n ih f hf
    have mf := (mapSpace_spec _ _ _).mp hf
    rw [reduce_succ op ((mapSpace_spec _ _ _).mpr (pointCutScale_maps hk mf)),
      reduce_succ op hf, merge_pointCutScale hk mf]
    exact ih _ ((mapSpace_spec _ _ _).mpr (merge_maps op mf n))

end IU862.Native.Arithmetic
end
