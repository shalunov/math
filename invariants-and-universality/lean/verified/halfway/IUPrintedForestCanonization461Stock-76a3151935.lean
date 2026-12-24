import IUPrintedForestLocalizedCanonizationStock
import IUCategoryNamedStabilizerCantorStock
import IUPrintedTheorem411Stock
import IUPrintedForestLocalizationToolsStock

universe u v w s
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section
namespace PrintedForestDiagramSpec
variable {M : Type v} [Countable M] (F : PrintedForestDiagramSpec.{u,v} M)
variable {Z : Type w} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
variable {I : Type s}

def ForestConclusion (S : I→Finset M) (D : Set (Z×F.Space))
    (K : I→Z→F.Space→F.Space→Prop) : Prop :=
  ∃ (W : Set Z), IsOpen W ∧ W.Nonempty ∧
    ∃ B : Set W, IsGδ B ∧ Dense B ∧
    ∃ (j : ∀ i,B→F.SupportedCut (S i)) (h : F.ForestInput B→F.genericSpace),
      (∀ i m, @Continuous B Ordinal.{u} _ ⊥ (fun z=>(j i z).val m)) ∧
      Measurable h ∧ ContinuousOn h (F.ForestGenericInput B) ∧ Injective h ∧
      (∀ p,(p.1.1.1,(h p).1)∈D) ∧
      (∀ p q m k,k≤F.height m→(Interval.Prefix (F.diagram m) k ((h p).1 m) ((h q).1 m) ↔
        Interval.Prefix (F.diagram m) k (p.2.1 m) (q.2.1 m))) ∧
      (∀ z x y a b i,K i z.1.1 (h (z,x,a)).1 (h (z,y,b)).1 ↔ F.Prefix (j i z).val x y) ∧
      (∀ i z,F.GenericCut (K i z.1.1) (j i z).val ∧
        ∀ k : F.Cut,k≤F.height→F.GenericCut (K i z.1.1) k→(j i z).val≤k) ∧
      ∀ (i : I) (E : Z→Z→Prop) (R : (Z×F.Space)→(Z×F.Space)→Prop),
        Equivalence E→Equivalence R→
        (∀ z x y,R (z,x) (z,y) ↔ K i z x y)→
        (∀ z w x y,E z w→F.Prefix F.height x y→R (z,x) (w,y))→
        ∀ (z w : B), E z.1.1 w.1.1→j i z=j i w ∧
          ∀ x y a b,R (z.1.1,(h (z,x,a)).1) (w.1.1,(h (w,y,b)).1) ↔ F.Prefix (j i z).val x y

set_option maxHeartbeats 9000000 in
theorem forest_canonization_461_of_widthTwo [Nonempty M] [Nonempty Z] [Countable I]
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (S : I→Finset M) (K : I→Z→F.Space→F.Space→Prop) (hE : ∀ i z,Equivalence (K i z))
    (hS : ∀ i z,F.Supports (↑(S i) : Set M) (K i z))
    (hAna : ∀ i,AnalyticSet {p : Z×F.Space×F.Space | K i p.1 p.2.1 p.2.2})
    (D : Set (Z×F.Space)) (hBP : BaireMeasurableSet D) (hD : ¬IsMeagre D) :
    F.ForestConclusion S D K := by
  let _ : PolishSpace F.Space := F.space_polish
  obtain ⟨W,O,hW,hWN,hO,hON,hDW⟩ := nonmeager_bp_local_rectangle D hBP hD
  let _ : PolishSpace W := hW.polishSpace
  let KW (i : I) (z : W) := K i z.1
  have hAW (i : I) : AnalyticSet {p : W×F.Space×F.Space | KW i p.1 p.2.1 p.2.2} :=
    (hAna i).preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨A,hAg,hAd,jW,hjW,hLocW⟩ := F.exists_parameter_continuous_least_cut_bank
    S KW (fun i z=>hE i z.1) (fun i z=>hS i z.1) hAW
  let C := CategoryAbsorption.clopenBasisDomain W
  let A0 : Set W := A∩C
  have hA0g : IsGδ A0 := hAg.inter (CategoryAbsorption.clopenBasisDomain_gdelta W)
  have hA0d : Dense A0 := dense_of_mem_residual (inter_mem (residual_of_dense_Gδ hAg hAd)
    (CategoryAbsorption.clopenBasisDomain_residual W))
  let _ : PolishSpace A0 := CategoryAbsorption.gdelta_subtype_polish hA0g
  let _ : Nonempty A0 := by
    let _ : Nonempty W := hWN.to_subtype
    obtain ⟨x,hx⟩ := hA0d.nonempty
    exact ⟨⟨x,hx⟩⟩
  let _ : ZeroDimensionalSpace A0 := by
    have hb := (IsInducing.subtypeVal : IsInducing (Subtype.val : A0→W)).isTopologicalBasis
      (isBasis_countableBasis W)
    apply ZeroDimensionalSpace.of_isTopologicalBasis ?_ hb
    rintro _ ⟨U,hU,rfl⟩
    have oU := isOpen_of_mem_countableBasis hU
    have he : ((Subtype.val : A0→W) ⁻¹' U)=Subtype.val ⁻¹' closure U := by
      ext x
      change x.val∈U ↔ x.val∈closure U
      refine ⟨fun h=>subset_closure h,fun h=>?_⟩
      have hx : x.val∈coborder U := mem_iInter.mp x.2.2 ⟨U,hU⟩
      have ht : x.val∈closure U∩coborder U := ⟨h,hx⟩
      rwa [closure_inter_coborder] at ht
    exact ⟨he.symm ▸ isClosed_closure.preimage continuous_subtype_val,oU.preimage continuous_subtype_val⟩
  let d : A0×F.Space→W×F.Space := Prod.map Subtype.val id
  have hd : IsDenseInducing d :=
    (show IsDenseInducing (Subtype.val : A0→W) from ⟨IsInducing.subtypeVal,hA0d.denseRange_val⟩).prodMap
      (show IsDenseInducing (id : F.Space→F.Space) from ⟨IsInducing.id,surjective_id.denseRange⟩)
  have hDA : d ⁻¹' {q : W×F.Space | q.2∈O → (q.1.1,q.2)∈D}∈residual _ :=
    (CategoryAbsorption.denseInducing_tendsto_residual hd).eventually hDW
  let KA (i : I) (z : A0) := KW i z.1
  have hAA (i : I) : AnalyticSet {p : A0×F.Space×F.Space | KA i p.1 p.2.1 p.2.2} :=
    (hAW i).preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hLoc (i : I) (z : A0) :
      ∃ V : Set A0,IsOpen V∧z∈V∧∀ t∈V,jW i t.1=jW i z.1 := by
    obtain ⟨V,hV,hz,h⟩ := hLocW i z.1 z.2.1
    exact ⟨Subtype.val ⁻¹' V,hV.preimage continuous_subtype_val,hz,
      fun t ht=>h t.1 ⟨t.2.1,ht⟩⟩
  obtain ⟨B0,hBg,hBd,H,hHm,hHc,hHi,hHrange,hHprefix,hHtest⟩ :=
    F.localized_actual_forest_canonization gap S KA (fun i z=>hE i z.1.1) (fun i z=>hS i z.1.1)
      hAA (fun i z=>jW i z.1) (fun i z=>(hjW i z.1).1) (fun i z=>(hjW i z.1).2)
      hLoc O hO hON _ hDA
  let B := (Subtype.val : A0→W) '' B0
  let e : B0≃ₜ B := nestedImageHomeomorph B0
  let l : F.ForestInput B→F.ForestInput B0 := Prod.map e.symm id
  have hl : Continuous l := e.symm.continuous.prodMap continuous_id
  have hlm : Measurable l := e.symm.continuous.measurable.prodMap measurable_id
  have hli : Injective l := e.symm.injective.prodMap injective_id
  have ep (z : B) : (e.symm z).1.1=z.1 := rfl
  let h (p : F.ForestInput B) : F.genericSpace := ⟨H (l p),(hHrange (l p)).1.2⟩
  let j (i : I) (z : B) := jW i z.1
  have hcut (i : I) (z : B) := hjW i z.1
  have ht (z : B) (x y : F.Space) (a b : PrintedCantor) (i : I) :
      K i z.1.1 (h (z,x,a)).1 (h (z,y,b)).1 ↔ F.Prefix (j i z).val x y := by
    exact hHtest (e.symm z) x y a b i
  refine ⟨W,hW,hWN,B,isGdelta_nested_image hA0g hBg,dense_nested_image hA0d hBd,j,h,
    ?_,(hHm.comp hlm).subtype_mk,?_,?_,?_,?_,ht,hcut,?_⟩
  · intro i m
    apply forest_discrete_continuous_of_local
    intro z
    have za : z.1∈A := (e.symm z).1.2.1
    obtain ⟨U,hU,hz,h⟩ := hLocW i z.1 za
    exact ⟨Subtype.val ⁻¹' U,hU.preimage continuous_subtype_val,hz,
      fun t ht=>congrArg (fun j : F.SupportedCut (S i)=>j.val m) (h t.1 ⟨(e.symm t).1.2.1,ht⟩)⟩
  · have hcomp : ContinuousOn (H ∘ l) (F.ForestGenericInput B) :=
      hHc.comp hl.continuousOn (fun _ hp=>hp)
    rw [continuousOn_iff_continuous_domRestrict] at hcomp ⊢
    exact hcomp.subtype_mk _
  · exact fun p q hpeq=>hli (hHi (congrArg Subtype.val hpeq))
  · intro p
    exact (hHrange (l p)).2 (hHrange (l p)).1.1
  · intro p q m k hk
    exact hHprefix (l p) (l q) m k
  · intro i E R _ hR hSections hFull z w hzw
    have rel (x : F.Space) : F.Prefix F.height x x := fun m=>
      (prefixEquivalence (F.ladder m) (F.count m) (F.diagram m) (F.height m)).refl _
    have move (x : F.Space) := hFull z.1.1 w.1.1 x x hzw (rel x)
    have eK (x y : F.Space) : K i z.1.1 x y ↔ K i w.1.1 x y := by
      rw [←hSections,←hSections]
      exact ⟨fun H=>hR.trans (hR.symm (move x)) (hR.trans H (move y)),
        fun H=>hR.trans (move x) (hR.trans H (hR.symm (move y)))⟩
    have forward (k : F.Cut) (T : F.GenericCut (K i z.1.1) k) :
        F.GenericCut (K i w.1.1) k := by
      obtain ⟨C,hC,hT⟩ := T
      exact ⟨C,hC,fun x hx y hy hxy=>(eK x y).mp (hT x hx y hy hxy)⟩
    have backward (k : F.Cut) (T : F.GenericCut (K i w.1.1) k) :
        F.GenericCut (K i z.1.1) k := by
      obtain ⟨C,hC,hT⟩ := T
      exact ⟨C,hC,fun x hx y hy hxy=>(eK x y).mpr (hT x hx y hy hxy)⟩
    refine ⟨Subtype.ext (le_antisymm
      ((hcut i z).2 _ (j i w).2.1 (backward _ (hcut i w).1))
      ((hcut i w).2 _ (j i z).2.1 (forward _ (hcut i z).1))),?_⟩
    intro x y a b
    let YZ := (h (z,y,b)).1
    let YW := (h (w,y,b)).1
    have cross : R (z.1.1,YZ) (w.1.1,YW) :=
      hFull _ _ _ _ hzw (fun m=>(hHprefix (l (z,y,b)) (l (w,y,b)) m _).mpr (rel y m))
    rw [←ht z x y a b i,←hSections]
    exact ⟨fun H=>hR.trans H (hR.symm cross),fun H=>hR.trans H cross⟩

/-- Printed Theorem 4.6.1 on the actual forest diagrams with the fixed
address-rank convention of the printed diagram construction. -/
theorem printed_forest_canonization_4_6_1 [Nonempty M] [Nonempty Z] [Countable I]
    (hTail : ∀ m (r : Rank (F.height m)) (h : IsSuccLimit r.1) n,
      ∃ q : Ordinal.{u},∃ d : ℕ,((F.ladder m).stages r.1 h n).1=ω*q+((3*(d+1) : ℕ) : Ordinal.{u}))
    (S : I→Finset M) (K : I→Z→F.Space→F.Space→Prop) (hE : ∀ i z,Equivalence (K i z))
    (hExt : ∀ i z x y,F.Prefix F.height x y→K i z x y)
    (hS : ∀ i z,F.Supports (↑(S i) : Set M) (K i z))
    (hAna : ∀ i,AnalyticSet {p : Z×F.Space×F.Space | K i p.1 p.2.1 p.2.2})
    (D : Set (Z×F.Space)) (hBP : BaireMeasurableSet D) (hD : ¬IsMeagre D) :
    F.ForestConclusion S D K := by
  have hs (i : I) (z : Z) : F.Supports (↑(S i) : Set M) (K i z) := by
    intro x y h
    by_cases p : F.Prefix F.height x y
    · exact hExt i z x y p
    · exact hS i z h
  exact F.forest_canonization_461_of_widthTwo (fun m=>printedWidthTwo_of_finiteTailSchedule (hTail m))
    S K hE hs hAna D hBP hD

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.printed_forest_canonization_4_6_1
