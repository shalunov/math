import IU862NativeRationalCreditGame

/-! Internal credit conservation along actual binary clopen trees.
A genuine decreasing tree with supported credits produces a closed
lower bound, via the canonical clopen law and Borel continuity. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6700000
set_option maxRecDepth 7000

variable {Γ : Type u} {C : Ctx M Γ}

def PointLe (M : Model.{u}) (f g : M.obj) :=
  ∀ x : Real M, M.sub (read M f x.v) (read M g x.v)

theorem dPointLe {f g : Γ → M.obj} (df : V C f) (dg : V C g) :
    D C (fun t => PointLe M (f t) (g t)) := by
  apply IU821FO.allR
  let x := (RV.view (V.last C)).v
  exact dSub (df.up.rd x) (dg.up.rd x)

theorem merge_numeric_le {f g : M.obj}
    (df : Maps M (IU882.C M) (NumberCuts M) f) (dg : Maps M (IU882.C M) (NumberCuts M) g)
    (h : PointLe M f g) (n : N M) : PointLe M (MergeAt M (CutOperator M false) f n)
      (MergeAt M (CutOperator M false) g n) := by
  intro x
  have c0 : M.mem (ChildTape M x n 0).v (IU882.C M) := (C_spec _).mpr ⟨_,rfl⟩
  have c1 : M.mem (ChildTape M x n 1).v (IU882.C M) := (C_spec _).mpr ⟨_,rfl⟩
  rw [merge_read,merge_read,cutOperator_read false (df.2 _ c0) (df.2 _ c1),
    cutOperator_read false (dg.2 _ c0) (dg.2 _ c1)]
  exact cut_add_mono (df.2 _ c0) (df.2 _ c1) (dg.2 _ c0) (dg.2 _ c1) (h _) (h _)

theorem reduce_numeric_le (n : N M) :
    ∀ f g, M.mem f (MapSpace M (IU882.C M) (NumberCuts M)) →
      M.mem g (MapSpace M (IU882.C M) (NumberCuts M)) → PointLe M f g →
      PointLe M (Reduce M (NumberCuts M) (CutOperator M false) f n)
        (Reduce M (NumberCuts M) (CutOperator M false) g n) := by
  apply D.ind (r:=fun n => ∀ f g, M.mem f (MapSpace M (IU882.C M) (NumberCuts M)) →
    M.mem g (MapSpace M (IU882.C M) (NumberCuts M)) → PointLe M f g →
    PointLe M (Reduce M (NumberCuts M) (CutOperator M false) f n)
      (Reduce M (NumberCuts M) (CutOperator M false) g n)) _ _ _ n
  · apply D.all
    apply D.all
    let f := (V.last (base M)).up
    let g := V.last (base M).up
    let n := (Num.norm (V.root M)).up.up
    exact (f.mem (V.const _)).imp ((g.mem (V.const _)).imp ((dPointLe f g).imp
      (dPointLe (vReduce _ _ f n) (vReduce _ _ g n))))
  · intro f g hf hg h
    rw [reduce_zero (numerical_additive M) hf,reduce_zero (numerical_additive M) hg]
    exact h
  · intro n ih f g hf hg h
    rw [reduce_succ (numerical_additive M) hf,reduce_succ (numerical_additive M) hg]
    have a := (mapSpace_spec _ _ _).mp hf
    have b := (mapSpace_spec _ _ _).mp hg
    exact ih _ _ ((mapSpace_spec _ _ _).mpr (merge_maps (numerical_additive M) a n))
      ((mapSpace_spec _ _ _).mpr (merge_maps (numerical_additive M) b n)) (merge_numeric_le a b h n)

def CreditLevel (M : Model.{u}) (F : M.obj) (n : N M) :=
  InternalGraph M (IU882.C M) (fun x => TapeMassAt M F n (view M x))

theorem creditLevel_graph (F : M.obj) (n : N M) :
    GraphOn M (IU882.C M) (CreditLevel M F n) (fun x => TapeMassAt M F n (view M x)) :=
  internal_graph_spec (vTapeMassAt F (Num.const n) (RV.view (V.root M)))

theorem creditLevel_read (F : M.obj) (n : N M) (x : Real M) :
    read M (CreditLevel M F n) x.v = TapeMassAt M F n x := by
  rw [at_read (creditLevel_graph F n) ((C_spec _).mpr ⟨x,rfl⟩),view_eq]

theorem vCreditLevel (F : M.obj) {n : Γ → N M} (dn : Num C n) :
    V C (fun t => CreditLevel M F (n t)) := by
  apply V.spec (r:=fun t B => GraphOn M (IU882.C M) B (fun x => TapeMassAt M F (n t) (view M x)))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last C).up)
    apply D.ex
    let x := V.last C.up.up
    exact (x.mem (V.const _)).and ((V.last C.up).up.eq
      (x.ord (vTapeMassAt F dn.up.up.up (RV.view x))))
  · exact fun t B => ⟨fun h => M.ext _ _ fun x => (h x).trans (creditLevel_graph _ _ x).symm,
      by rintro rfl; exact creditLevel_graph _ _⟩

theorem creditLevel_maps {F : M.obj} (f : Maps M (WeightDomain M) (NumberCuts M) F) (n : N M) :
    Maps M (IU882.C M) (NumberCuts M) (CreditLevel M F n) := by
  apply maps_of_graph (creditLevel_graph _ _)
  intro x hx
  obtain ⟨r,rfl⟩ := (C_spec _).mp hx
  rw [view_eq]
  exact f.2 _ (pair_mem n.ok hx)

def CreditConserves (M : Model.{u}) (F : M.obj) :=
  ∀ (n : N M) (x : Real M), M.sub (TapeMassAt M F n x)
    (CutAdd M (TapeMassAt M F (S n) (ChildTape M x n 0))
      (TapeMassAt M F (S n) (ChildTape M x n 1)))

theorem creditPoint_conserves {F : M.obj} (f : Maps M (WeightDomain M) (NumberCuts M) F)
    (h : CreditConserves M F) (n : N M) :
    PointLe M (CreditLevel M F n) (MergeAt M (CutOperator M false) (CreditLevel M F (S n)) n) := by
  intro x
  have p (b : N M) : M.mem (TapeMassAt M F (S n) (ChildTape M x n b)) (NumberCuts M) :=
    f.2 _ (pair_mem (S n).ok ((C_spec _).mpr ⟨_,rfl⟩))
  rw [creditLevel_read,merge_read,creditLevel_read,creditLevel_read,cutOperator_read false (p 0) (p 1)]
  exact h n x

theorem creditRoot_le_reduced {F : M.obj} (f : Maps M (WeightDomain M) (NumberCuts M) F)
    (h : CreditConserves M F) (n : N M) :
    PointLe M (CreditLevel M F 0)
      (Reduce M (NumberCuts M) (CutOperator M false) (CreditLevel M F n) n) := by
  apply D.ind (r:=fun n => PointLe M (CreditLevel M F 0)
    (Reduce M (NumberCuts M) (CutOperator M false) (CreditLevel M F n) n)) _ _ _ n
  · let j := Num.norm (V.root M)
    exact dPointLe (V.const _) (vReduce _ _ (vCreditLevel F j) j)
  · rw [reduce_zero (numerical_additive M) ((mapSpace_spec _ _ _).mpr (creditLevel_maps f 0))]
    exact fun _ _ h => h
  · intro n ih
    rw [reduce_succ (numerical_additive M) ((mapSpace_spec _ _ _).mpr (creditLevel_maps f (S n)))]
    have p := reduce_numeric_le n _ _ ((mapSpace_spec _ _ _).mpr (creditLevel_maps f n))
      ((mapSpace_spec _ _ _).mpr (merge_maps (numerical_additive M) (creditLevel_maps f (S n)) n))
      (creditPoint_conserves f h n)
    exact fun x r q => p x r (ih x r q)

theorem credit_le_clopen_level {F g K : M.obj}
    (f : Maps M (WeightDomain M) (NumberCuts M) F)
    (p : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) g)
    (c : CreditConserves M F) {n : N M} (loc : TapeLocal M K n)
    (d : ∀ x : Real M, M.mem x.v K → M.sub (TapeMassAt M F n x) (TapeMassAt M g n x))
    (z : ∀ x : Real M, ¬ M.mem x.v K → TapeMassAt M F n x = M.empty) (x : Real M) :
    M.sub (TapeMassAt M F 0 x) (ClopenMass M (NumberCuts M) M.empty (CutOperator M false) g K) := by
  have a : PointLe M (CreditLevel M F n) (MarkedWeights M M.empty g K n) := by
    intro t
    rw [creditLevel_read,marked_read,MarkValue]
    by_cases tk : M.mem t.v K
    · rw [ite_eq_left tk]
      exact d t tk
    · rw [ite_eq_right tk,z t tk]
      exact fun _ h => h
  have b := reduce_numeric_le n _ _ ((mapSpace_spec _ _ _).mpr (creditLevel_maps f n))
    ((mapSpace_spec _ _ _).mpr (marked_maps (numerical_additive M) p n)) a x
  have h := creditRoot_le_reduced f c n x
  rw [creditLevel_read] at h
  rw [clopen_value_independent_of_point (numerical_additive M) p loc x,← mass_of_depth (numerical_additive M) p loc] at b
  exact fun q a => b _ (h _ a)

theorem credit_closed_lower {Borel laws F G K : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (cancel : BoundedCutCancel M)
    (f : Maps M (WeightDomain M) (NumberCuts M) F) (c : CreditConserves M F)
    (g : Maps M M.omega (ActualBorel M) G) (down : Decreasing M G)
    (b : M.mem K (ActualBorel M)) (agree : ∀ z, M.mem z K ↔ ∀ n : N M, M.mem z (read M G n.v))
    (sizes : ∀ n : N M, TapeLocal M (read M G n.v) n)
    (accept : ∀ n : N M, ∀ x : Real M, M.mem x.v (read M G n.v) →
      M.sub (TapeMassAt M F n x) (TapeMassAt M (ProductWeight M laws) n x))
    (reject : ∀ n : N M, ∀ x : Real M, ¬ M.mem x.v (read M G n.v) →
      TapeMassAt M F n x = M.empty) (x : Real M) :
    M.sub (TapeMassAt M F 0 x) (read M (ActualMeasure M (ProductClopen M laws)) K) := by
  have inf := numeric_product_continuity_above ad μ cancel G K g b down agree
  apply inf.2.2
  · exact f.2 _ (pair_mem (0 : N M).ok ((C_spec _).mpr ⟨_,rfl⟩))
  · intro n
    rw [values_read,actual_borel_probability_clopen (numeric_product_content μ)
      ⟨((actualBorel_spec _).mp (g.2 _ n.ok)).1,n,sizes n⟩]
    change M.sub (TapeMassAt M F 0 x) (read M (ClopenLaw M (NumberCuts M) M.empty (CutOperator M false) (ProductWeight M laws)) (read M G n.v))
    rw [at_read (clopenLaw_graph _ _ _ _) ((clopenSpace_spec _).mpr
      ⟨((actualBorel_spec _).mp (g.2 _ n.ok)).1,n,sizes n⟩)]
    exact credit_le_clopen_level f (numeric_product_weights μ) c (sizes n) (accept n) (reject n) x

end IU862.Native.Arithmetic
end
