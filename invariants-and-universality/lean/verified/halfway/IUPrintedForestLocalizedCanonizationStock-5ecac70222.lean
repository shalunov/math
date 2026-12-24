import IUPrintedForestDisagreementAndSupportFusedStock
import IUPrintedForestParameterBanksFusedStock
import IUPrintedForestUnaryCopyFusedStock
import IUCategoryProjectionPreservingAbsorptionStock

universe u v w s
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec
variable {M : Type v} [Countable M] (F : PrintedForestDiagramSpec.{u,v} M)
variable {Z : Type w} [TopologicalSpace Z] [PolishSpace Z]

/-- The request index need not have the universe of the forest factors. -/
theorem shared_dictionary_universe {I : Type s} [Countable I] [Nonempty Z]
    (C : I→PhysicalPayloadChart.{max v (u+1),0}) (U : ∀ i,Set (Z×(C i).Space))
    (hU : ∀ i,IsOpen (U i) ∧ Dense (U i))
    (O : ℕ→Set (Z×F.Space)) (hO : ∀ n,IsOpen (O n) ∧ Dense (O n)) :
    ∃ (Q : PrintedBottomWordCode) (B : Set Z), Dense B ∧ IsGδ B ∧
      (∀ m n w,Q.encode m n w∈printedLookupPool (Nat.unpair (Nat.unpair m).2).1) ∧
      ∀ z∈B,F.ParameterTestSupports O Q z ∧ ∀ i,(C i).SupportsAt (U i) Q z := by
  let G : ℕ ⊕ I→PhysicalPayloadChart.{max v (u+1),0}
    | .inl _ => F.sameWholeChart
    | .inr i => C i
  let T : ∀ i,Set (Z×(G i).Space)
    | .inl n => F.sameWholeParam.symm ⁻¹' O n
    | .inr i => U i
  have hT (i) : IsOpen (T i) ∧ Dense (T i) := by
    cases i with
    | inl n => exact ⟨(hO n).1.preimage F.sameWholeParam.continuous_symm,
        F.sameWholeParam.symm.isOpenQuotientMap.dense_preimage_iff.mpr (hO n).2⟩
    | inr i => exact hU i
  obtain ⟨Q,B,hB,hG,hQ,hBoth⟩ := PhysicalPayloadChart.parametric_joint_dictionary G T
    (fun i=>(hT i).1) (fun i=>(hT i).2) (fun m=>printedLookupPool (Nat.unpair (Nat.unpair m).2).1)
    (fun m=>printedLookupPool_open_nonempty _)
  exact ⟨Q,B,hB,hG,hQ,fun z hz=>⟨F.sameWhole_native_supports Q O z (fun n=>hBoth z hz (.inl n)),
    fun i=>hBoth z hz (.inr i)⟩⟩

set_option maxHeartbeats 6000000 in
/-- Actual forest canonization on the localized parameter space. The
given cut bank comes from the continuous least-cut theorem, not an
assumption about the behaviour of the constructed output. -/
theorem localized_actual_forest_canonization
    [Nonempty M] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] [ZeroDimensionalSpace Z]
    {I : Type s} [Countable I]
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (S : I→Finset M)
    (K : I→Z→F.Space→F.Space→Prop) (hE : ∀ i z,Equivalence (K i z))
    (hS : ∀ i z,F.Supports (↑(S i) : Set M) (K i z))
    (hAna : ∀ i,AnalyticSet {p : Z×F.Space×F.Space | K i p.1 p.2.1 p.2.2})
    (j : ∀ i,Z→F.SupportedCut (S i)) (hJ : ∀ i z,F.GenericCut (K i z) (j i z).val)
    (hMin : ∀ i z k,k≤F.height→F.GenericCut (K i z) k→(j i z).val≤k)
    (hConst : ∀ i z,∃ V : Set Z,IsOpen V ∧ z∈V ∧ ∀ q∈V,j i q=j i z)
    (V : Set F.Space) (hV : IsOpen V) (hVN : V.Nonempty)
    (D : Set (Z×F.Space)) (hD : D∈residual _) :
    ∃ B : Set Z,IsGδ B ∧ Dense B ∧
    ∃ h : F.ForestInput B→F.Space,Measurable h ∧ ContinuousOn h (F.ForestGenericInput B) ∧ Injective h ∧
      (∀ p,h p∈V∩F.genericSpace ∧ (p.1.1,h p)∈D) ∧
      (∀ p q m k,Interval.Prefix (F.diagram m) k (h p m) (h q m) ↔
        Interval.Prefix (F.diagram m) k (p.2.1 m) (q.2.1 m)) ∧
      ∀ z x y s t i,K i z.1 (h (z,x,s)) (h (z,y,t)) ↔ F.Prefix (j i z.1).val x y := by
  let _ : PolishSpace F.Space := F.space_polish
  let C := Classical.choice F.exists_corpusCoding
  let root : M := Classical.choice inferInstance
  have he (i : I) (z : Z) {x y} (h : F.Prefix F.height x y) : K i z x y :=
    hS i z (fun m _=>h m)
  choose G hG hd gPos using fun i=>F.parameter_positive_family (S i) (K i) (hE i) (he i) (hAna i)
    (j i) (hJ i) (hConst i)
  let main : Set (Z×F.Space) := D∩ ⋂ i,G i
  have hm : main∈residual _ := inter_mem hD (countable_iInter_mem.mpr fun i=>residual_of_dense_Gδ (hG i) (hd i))
  obtain ⟨O,hOpen,hDense,hAll⟩ := residual_contains_denseOpen_tests hm
  let J := Σ i : I, ∀ m : ↥(S i),F.ViewType m.1
  let _ (i : I) (m : ↥(S i)) : Countable (F.ViewType m.1) := by
    let _ : Countable (Rank (F.height m.1)) := F.count m.1
    infer_instance
  let _ : Countable J := inferInstance
  let chart (p : J) := F.viewProduct (supportIndex (S p.1)) p.2
  choose T hT hBad using fun p : J=>C.parameter_negative_family (S p.1) (K p.1) (hE p.1) (hS p.1)
    (hAna p.1) gap (j p.1) (hMin p.1) (hConst p.1) p.2
  obtain ⟨Q,B,hB,hGB,hQ,hBoth⟩ := F.shared_dictionary_universe
    (fun p : J×ℕ=>chart p.1) (fun p=>T p.1 p.2) (fun p=>hT p.1 p.2)
    O (fun n=>⟨hOpen n,hDense n⟩)
  let v : B×F.Space→Z×F.Space := fun q=>(q.1.1,q.2)
  have hv : Continuous v := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let U (n : ℕ) := v ⁻¹' O n
  have hU (n : ℕ) : IsOpen (U n) := (hOpen n).preimage hv
  have hSec (z : B) : F.ParameterTestSupports U Q z := (hBoth z.1 z.2).1
  let _ : ZeroDimensionalSpace B := InvariantsUniversality.Chapter4.CategoryAbsorption.zeroDimensional_subtype B
  obtain ⟨R,hM,hC,hI,hV',hPrefix⟩ := C.actual_countable_forest_unary_copy Q root hQ gap V hV hVN U hU hSec
  let h (p : F.ForestInput B) := FamilyMap (R p) (C.source Q p.2.1)
  have read (p : F.ForestInput B) : (p.1.1,h p)∈main := hAll _ (hV' p).2
  refine ⟨B,hGB,hB,h,hM,hC,hI,fun p=>⟨(hV' p).1,(read p).1⟩,hPrefix,?_⟩
  intro z x y s t i
  let p : F.ForestInput B := (z,x,s)
  let q : F.ForestInput B := (z,y,t)
  change K i z.1 (h p) (h q) ↔ F.Prefix (j i z.1).val x y
  constructor
  · intro hYes
    by_contra hJno
    obtain ⟨view,hFit⟩ := C.realized_views (supportIndex (S i)) Q gap x y
    let idx := supportIndex (S i)
    let b : J := ⟨i,view⟩
    have bad : C.BadPanel (S i) view (j i z.1) := by
      refine ⟨⟨x,y,hFit⟩,?_⟩
      by_contra hnone
      apply hJno
      intro m
      by_cases hm : m∈S i
      · have hgt : ¬F.viewCut (view ⟨m,hm⟩)<(j i z.1).val m := fun hnow=>hnone ⟨⟨m,hm⟩,hnow⟩
        exact C.fits_prefix_le m (hFit ⟨m,hm⟩) (le_of_not_gt hgt)
      · have eq := (j i z.1).2.2 m hm
        rw [eq]
        exact fun r hr=>False.elim (not_lt_zero hr)
    obtain ⟨d,hd,hRead⟩ := C.actual_product_comparison_hit idx Q hQ gap x y view hFit z.1 (T b)
      (fun n=>(hT b n).1) (fun n=>(hBoth z.1 z.2).2 (b,n))
    have hFalse := hBad b z.1 d hd bad
    apply hFalse
    have align {b : Bool} (r : F.ForestInput B) (eq : r.2.1=(if b then y else x)) (m : ↥(S i)) :
        Interval.Prefix (F.diagram m.1) (F.height m.1)
          (h r m.1) (F.viewProductRead idx view d m b) := by
      let rel := prefixEquivalence (F.ladder m.1) (F.count m.1) (F.diagram m.1) (F.height m.1)
      have hBefore : Interval.Prefix (F.diagram m.1) (F.height m.1)
        (C.source Q r.2.1 m.1) (h r m.1) := (R r m.1).prefixRelated _ _
      exact rel.trans (rel.symm hBefore) (eq.symm ▸ hRead m b)
    let a : F.Space := F.extendFrom (S i) (fun m=>F.viewProductRead idx view d m false)
    let b' : F.Space := F.extendFrom (S i) (fun m=>F.viewProductRead idx view d m true)
    have hLeft : K i z.1 (h p) a := by
      apply hS i z.1
      intro m hm
      let aa : (F.subfamily (Subtype.val : ↥(S i)→M)).Space := fun m=>F.viewProductRead idx view d m false
      have ea : a m = aa ⟨m,hm⟩ := F.extendFrom_read (S i) aa ⟨m,hm⟩
      exact ea.symm ▸ align (b:=false) p rfl ⟨m,hm⟩
    have hRight : K i z.1 (h q) b' := by
      apply hS i z.1
      intro m hm
      let bb : (F.subfamily (Subtype.val : ↥(S i)→M)).Space := fun m=>F.viewProductRead idx view d m true
      have eb : b' m = bb ⟨m,hm⟩ := F.extendFrom_read (S i) bb ⟨m,hm⟩
      exact eb.symm ▸ align (b:=true) q rfl ⟨m,hm⟩
    exact (hE i z.1).trans ((hE i z.1).symm hLeft) ((hE i z.1).trans hYes hRight)
  · intro hOrig
    have hp := mem_iInter.mp (read p).2 i
    have hq := mem_iInter.mp (read q).2 i
    exact gPos i z.1 _ _ hp hq (fun m=>(hPrefix p q m _).mpr (hOrig m))

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.localized_actual_forest_canonization
