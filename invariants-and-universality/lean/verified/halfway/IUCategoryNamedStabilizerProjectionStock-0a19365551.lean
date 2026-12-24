import IUCategoryNamedStabilizerDescentStock

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

variable {X W Z Y : Type*}
    [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [BaireSpace W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace Z] [BaireSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace Y] {j : Y→ℕ→Bool}

theorem substitutePoint_trans (e : RegularOpen X≃o RegularOpen W)
    (d : RegularOpen W≃o RegularOpen Z) (hj : MeasurableEmbedding j)
    (r : NicePointName (X:=X) j) :
    substitutePoint (e.trans d) hj r = substitutePoint d hj (substitutePoint e hj r) :=
  Subtype.ext rfl

theorem substitutePoint_symm (e : RegularOpen X≃o RegularOpen W)
    (hj : MeasurableEmbedding j) (r : NicePointName (X:=X) j) :
    substitutePoint e.symm hj (substitutePoint e hj r)=r := by
  apply Subtype.ext
  funext n
  exact e.symm_apply_apply _

variable [Nonempty Y]

theorem namedRelated_substitute (e : RegularOpen X≃o RegularOpen W)
    [Nonempty X] [StandardBorelSpace X]
    (hj : MeasurableEmbedding j) (R : Y→Y→Prop)
    (r s : NicePointName (X:=X) j) (h : namedRelated hj R r s) :
    namedRelated hj R (substitutePoint e hj r) (substitutePoint e hj s) := by
  obtain ⟨p,mp,hp,hcov⟩ := orderIso_exists_category_reader e
  have hr := read_substitutePoint_eq_comp_reader e mp hcov hj r
  have hs := read_substitutePoint_eq_comp_reader e mp hcov hj s
  exact (namedRelated_iff_of_residualEq hj hr hs).mpr (hp.eventually h)

theorem namedRelated_substitute_iff (e : RegularOpen X≃o RegularOpen W)
    [Nonempty X] [StandardBorelSpace X] [Nonempty W] [StandardBorelSpace W]
    (hj : MeasurableEmbedding j) (R : Y→Y→Prop)
    (r s : NicePointName (X:=X) j) :
    namedRelated hj R (substitutePoint e hj r) (substitutePoint e hj s) ↔
      namedRelated hj R r s := by
  refine ⟨fun h=>?_,namedRelated_substitute e hj R r s⟩
  have h' := namedRelated_substitute e.symm hj R _ _ h
  simpa only [substitutePoint_symm] using h'

omit [BaireSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem namedRelated_equivalence (hj : MeasurableEmbedding j) {R : Y→Y→Prop}
    (hR : Equivalence R) : Equivalence (namedRelated (X:=X) hj R) where
  refl r := Eventually.of_forall fun x => hR.refl (readNicePoint hj r x)
  symm h := h.mono fun _ hx=>hR.symm hx
  trans h h' := (h.and h').mono fun _ hh=>hR.trans hh.1 hh.2

theorem named_stabilizer_replace_representative (e : RegularOpen X≃o RegularOpen X)
    [Nonempty X] [StandardBorelSpace X]
    (hj : MeasurableEmbedding j) {R : Y→Y→Prop} (hR : Equivalence R)
    (r s : NicePointName (X:=X) j) (h : namedRelated hj R r s) :
    namedRelated hj R (substitutePoint e hj r) r ↔
      namedRelated hj R (substitutePoint e hj s) s := by
  have eq := namedRelated_equivalence hj hR (X:=X)
  have hmove := namedRelated_substitute e hj R r s h
  exact ⟨fun q=>eq.trans (eq.symm hmove) (eq.trans q h),
    fun q=>eq.trans hmove (eq.trans q (eq.symm h))⟩

#print axioms namedRelated_substitute_iff
#print axioms named_stabilizer_replace_representative
end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

theorem categoryTruth_isOpen {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {A : Set X} (oA : IsOpen A) :
    categoryTruth A oA.baireMeasurableSet=regularizeOpen A :=
  (RegularOpen.eq_iff_residualEq _ _).mpr
    ((categoryTruth_reads _ _).trans (regularizeOpen_eventuallyEq oA).symm)

variable {X W S Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Nonempty X] [Nonempty S] [MeasurableSpace Y] [Nonempty Y]

omit [Nonempty X] [Nonempty S] in
/-- Passing from the agreed regular-open projection values to every
Borel value uses comeager equivalence on the actual two projections. -/
theorem projectionIso_read_ground
    (J : RegularOpen (X×S) ≃o RegularOpen (W×S))
    (p : W→X) (hp : Continuous p) (hcat : Tendsto p (residual W) (residual X))
    (hJ : ∀ U : RegularOpen X, J (regularizeOpen (Prod.fst ⁻¹' U.val))=
      regularizeOpen ((p ∘ Prod.fst) ⁻¹' U.val))
    (A : Set X) (mA : MeasurableSet A) :
    J (categoryTruth (Prod.fst ⁻¹' A : Set (X×S))
        ((measurable_fst mA).baireMeasurableSet)) =
      categoryTruth ((p ∘ Prod.fst) ⁻¹' A : Set (W×S))
        (((hp.measurable.comp measurable_fst) mA).baireMeasurableSet) := by
  let U := categoryTruth A mA.baireMeasurableSet
  have ev := Filter.eventuallyEqSet_iff.mp (categoryTruth_reads A mA.baireMeasurableSet)
  have h₀ : Tendsto (Prod.fst : X×S→X) (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst
  have h₁ : Tendsto (p ∘ (Prod.fst : W×S→W)) (residual _) (residual _) :=
    hcat.comp (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst)
  have e₀ : (Prod.fst ⁻¹' U.val : Set (X×S)) =ᵇ Prod.fst ⁻¹' A :=
    Filter.eventuallyEqSet_iff.mpr (h₀.eventually ev)
  have e₁ : ((p ∘ Prod.fst) ⁻¹' U.val : Set (W×S)) =ᵇ (p ∘ Prod.fst) ⁻¹' A :=
    Filter.eventuallyEqSet_iff.mpr (h₁.eventually ev)
  have r₀ := categoryTruth_congr_residual e₀
    (U.isOpen.preimage continuous_fst).baireMeasurableSet (measurable_fst mA).baireMeasurableSet
  have r₁ := categoryTruth_congr_residual e₁
    (U.isOpen.preimage (hp.comp continuous_fst)).baireMeasurableSet
    (((hp.measurable.comp measurable_fst) mA).baireMeasurableSet)
  rw [categoryTruth_isOpen (U.isOpen.preimage continuous_fst)] at r₀
  rw [categoryTruth_isOpen (U.isOpen.preimage (hp.comp continuous_fst))] at r₁
  exact (congrArg J r₀.symm).trans ((hJ U).trans r₁)

/-- A projection-preserving Boolean isomorphism transports the actual
named Borel output, not just the truth of one particular test. -/
theorem projectionIso_read_named_output
    (J : RegularOpen (X×S) ≃o RegularOpen (W×S))
    (p : W→X) (hp : Continuous p) (hcat : Tendsto p (residual W) (residual X))
    (hJ : ∀ U : RegularOpen X, J (regularizeOpen (Prod.fst ⁻¹' U.val))=
      regularizeOpen ((p ∘ Prod.fst) ⁻¹' U.val))
    {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j) (f : X→Y) (mf : Measurable f) :
    readNicePoint hj (substitutePoint J hj
      (toNicePoint hj (f ∘ (Prod.fst : X×S→X)) (mf.comp measurable_fst))) =ᵇ
      f ∘ p ∘ (Prod.fst : W×S→W) := by
  obtain ⟨q,mq,hq,hcov⟩ := orderIso_exists_category_reader J
  have hProj : Prod.fst ∘ q =ᵇ p ∘ (Prod.fst : W×S→W) := by
    obtain ⟨i,hi⟩ := exists_nicePoint_code X
    have hBits (n : ℕ) : ∀ᵇ w : W×S, i (q w).1 n=true ↔ i (p w.1) n=true := by
      let A : Set X := i ⁻¹' (Function.eval n ⁻¹' {true})
      have mA : MeasurableSet A := hi.measurable ((measurable_pi_apply n) (measurableSet_singleton true))
      have ev := (hcov (Prod.fst ⁻¹' A) (measurable_fst mA)).symm.trans
        (projectionIso_read_ground J p hp hcat hJ A mA)
      exact Filter.eventuallyEqSet_iff.mp ((categoryTruth_reads _ _).symm.trans
        (((RegularOpen.eq_iff_residualEq _ _).mp ev).trans (categoryTruth_reads _ _)))
    filter_upwards [eventually_countable_forall.mpr hBits] with w hw
    apply hi.injective
    funext n
    exact Bool.eq_iff_iff.mpr (hw n)
  exact (substitute_toNicePoint_read J mq hq hcov hj (f ∘ Prod.fst) (mf.comp measurable_fst)).trans
    (hProj.mono fun w hw=>congrArg f hw)

#print axioms projectionIso_read_named_output
end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

variable {X W S Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Nonempty X] [Nonempty W] [Nonempty S] [MeasurableSpace Y] [Nonempty Y]

/-- Two projection-preserving isomorphisms turn equality of literal
named stabilizers into an exact test on these two physical maps.
The same implication is used for both preservation and reflection. -/
theorem namedStabilizer_compares_two_projections
    {jX : X→ℕ→Bool} (hX : MeasurableEmbedding jX)
    {jY : Y→ℕ→Bool} (hY : MeasurableEmbedding jY)
    (F : X→X→Prop) (R : Y→Y→Prop)
    (f : X→Y) (mf : Measurable f)
    (p₀ p₁ : W→X) (hp₀ : Continuous p₀) (hp₁ : Continuous p₁)
    (hcat₀ : Tendsto p₀ (residual W) (residual X))
    (hcat₁ : Tendsto p₁ (residual W) (residual X))
    (J₀ J₁ : RegularOpen (X×S)≃o RegularOpen (W×S))
    (hJ₀ : ∀ U : RegularOpen X, J₀ (regularizeOpen (Prod.fst ⁻¹' U.val))=
      regularizeOpen ((p₀ ∘ Prod.fst) ⁻¹' U.val))
    (hJ₁ : ∀ U : RegularOpen X, J₁ (regularizeOpen (Prod.fst ⁻¹' U.val))=
      regularizeOpen ((p₁ ∘ Prod.fst) ⁻¹' U.val))
    (hStab :
      let x : NicePointName (X:=X×S) jX := toNicePoint hX Prod.fst measurable_fst
      let y : NicePointName (X:=X×S) jY := toNicePoint hY (f ∘ Prod.fst) (mf.comp measurable_fst)
      ∀ e : RegularOpen (X×S)≃o RegularOpen (X×S),
        namedRelated hY R (substitutePoint e hY y) y ↔
          namedRelated hX F (substitutePoint e hX x) x) :
    (∀ᵇ w : W, R (f (p₀ w)) (f (p₁ w))) ↔ ∀ᵇ w : W, F (p₀ w) (p₁ w) := by
  let e := J₀.trans J₁.symm
  have he : e.trans J₁=J₀ := by
    apply OrderIso.ext
    funext u
    exact J₁.apply_symm_apply (J₀ u)
  let x : NicePointName (X:=X×S) jX := toNicePoint hX Prod.fst measurable_fst
  let y : NicePointName (X:=X×S) jY := toNicePoint hY (f ∘ Prod.fst) (mf.comp measurable_fst)
  have HTx : substitutePoint J₁ hX (substitutePoint e hX x)=substitutePoint J₀ hX x := by
    rw [←substitutePoint_trans,he]
  have HTy : substitutePoint J₁ hY (substitutePoint e hY y)=substitutePoint J₀ hY y := by
    rw [←substitutePoint_trans,he]
  have pr₀ := projectionIso_read_named_output J₀ p₀ hp₀ hcat₀ hJ₀ hX id measurable_id
  have pr₁ := projectionIso_read_named_output J₁ p₁ hp₁ hcat₁ hJ₁ hX id measurable_id
  have po₀ := projectionIso_read_named_output J₀ p₀ hp₀ hcat₀ hJ₀ hY f mf
  have po₁ := projectionIso_read_named_output J₁ p₁ hp₁ hcat₁ hJ₁ hY f mf
  have inEq : namedRelated hX F (substitutePoint e hX x) x ↔
      ∀ᵇ w : W×S, F (p₀ w.1) (p₁ w.1) := by
    rw [←namedRelated_substitute_iff J₁ hX F (substitutePoint e hX x) x,HTx]
    exact namedRelated_iff_of_residualEq hX pr₀ pr₁
  have outEq : namedRelated hY R (substitutePoint e hY y) y ↔
      ∀ᵇ w : W×S, R (f (p₀ w.1)) (f (p₁ w.1)) := by
    rw [←namedRelated_substitute_iff J₁ hY R (substitutePoint e hY y) y,HTy]
    exact namedRelated_iff_of_residualEq hY po₀ po₁
  have fstCat : Tendsto (Prod.fst : W×S→W) (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst
  have lift (P : W→Prop) : (∀ᵇ w : W×S,P w.1) ↔ ∀ᵇ w : W,P w := by
    refine ⟨fun h=>?_,fun h=>fstCat.eventually h⟩
    have hs := InvariantsUniversality.Chapter4.Interval.eventually_comeager_sections h
    filter_upwards [hs] with w hw
    obtain ⟨q,hq⟩ := (dense_of_mem_residual hw).nonempty
    exact hq
  exact (lift (fun w=>R (f (p₀ w)) (f (p₁ w)))).symm.trans
    (outEq.symm.trans ((hStab e).trans (inEq.trans (lift (fun w=>F (p₀ w) (p₁ w))))))

#print axioms namedStabilizer_compares_two_projections
end
end InvariantsUniversality.Chapter4.CategoryNames
