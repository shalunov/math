import IUPrintedTheorem452Stock

universe u v w z
namespace InvariantsUniversality.Chapter4.Interval
open Set Function MeasureTheory Filter
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000

/-- A single actual Borel restriction reflects a joint canonical
palette, not just the separate value sets of its countably many
coordinates. The input reduction and its exact symbol spectrum remain
physical; no countability hypothesis on the color spaces is needed. -/
theorem printedJointPairColors_from_reduction {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) {X : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] (F : X→X→Prop)
    (hc : Countable (Rank a)) (ha : 0<a)
    {J : Type w} [Countable J] {Y : J→Type z}
    [∀ j,MeasurableSpace (Y j)] [∀ j,StandardBorelSpace (Y j)]
    (c : ∀ j,PrintedInequivalentPair (printedDiagramSpec M.schedule)→Y j)
    (hC : ∀ j,PrintedPairColoringValid M (c j))
    (f : X→ActualDiagram M) (mf : Measurable f)
    (red : ∀ x y,F x y↔ActualPrefix M a (f x) (f y)) :
    ∃ (B : Set (ActualDiagram M)) (q : PrintedPairSymbols a→(∀ j,Y j)),
      MeasurableSet B ∧
      (∃ g : X→ActualDiagram M,Measurable g ∧ range g⊆B ∧
        ∀ x y,F x y↔ActualPrefix M a (g x) (g y)) ∧
      ∀ (p : PrintedInequivalentPair (printedDiagramSpec M.schedule)),
        p.1.1∈B→p.1.2∈B→
        (fun j=>c j p)∈q '' range (printedPairSymbol M.schedule ∘ printedReductionPair M F f red) := by
  let D := printedDiagramSpec M.schedule
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish D
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  have hUniv : BaireMeasurableSet (univ : Set (ActualDiagram M)) := isOpen_univ.baireMeasurableSet
  have hn : (univ : Set (ActualDiagram M))ᶜ∉residual _ := by
    intro h
    let _ : Nonempty (ActualDiagram M) := ⟨diagramDefault D⟩
    obtain ⟨x,hx⟩ := (dense_of_mem_residual h).nonempty
    exact hx (mem_univ x)
  obtain ⟨_,q,H,_,mH,_,_,_,hP,_,factor⟩ := printed_theorem_4_5_1 M hc ha
    (I:=Empty) (J:=J) (Y:=Y)
    (fun i=>nomatch i) (fun i=>nomatch i) (fun i=>nomatch i) (fun i=>nomatch i)
    univ hUniv hn c (fun j=>(hC j).1) (fun j=>(hC j).2.1) (fun j=>(hC j).2.2)
  let qr (p : PrintedPairSymbols a) (j : J) := q j p.1.1 p.1.2
  let A := qr '' range (printedPairSymbol M.schedule ∘ printedReductionPair M F f red)
  have hA : MeasurableSet A :=
    ((countable_univ : (univ : Set (PrintedPairSymbols a)).Countable).mono (subset_univ _)).image qr
      |>.measurableSet
  let port (x : X) : ActualDiagram M×PrintedCantor := (f x,fun _=>false)
  let g := H ∘ port
  have mg : Measurable g := mH.comp (mf.prodMk measurable_const)
  have rg (x y : X) : F x y ↔ ActualPrefix M a (g x) (g y) :=
    (red x y).trans (hP a le_rfl (port x) (port y)).symm
  have good (p : {p : X×X // ¬F p.1 p.2}) : (fun j=>c j (printedReductionPair M F g rg p))∈A := by
    let e := printedReductionPair M F f red p
    let r := printedPairFirstDifference M.schedule e
    obtain ⟨hpr,hr⟩ := printedPairFirstDifference_spec M.schedule e
    refine ⟨printedPairSymbol M.schedule e,mem_range_self p,?_⟩
    funext j
    exact (factor j r (port p.1.1) (port p.1.2) hpr hr (printedReductionPair M F g rg p).2).symm
  let C (p : PrintedInequivalentPair D) := fun j=>c j p
  let Bad (x y : ActualDiagram M) := ∃ he : ¬ActualPrefix M a x y,C ⟨(x,y),he⟩∉A
  have hB : MeasurableSet {p : ActualDiagram M×ActualDiagram M | Bad p.1 p.2} := by
    have E : {p : ActualDiagram M×ActualDiagram M | Bad p.1 p.2} = Subtype.val '' (C ⁻¹' Aᶜ) := by
      ext p
      constructor
      · rintro ⟨he,ht⟩
        exact ⟨⟨p,he⟩,ht,rfl⟩
      · rintro ⟨⟨q,he⟩,ht,rfl⟩
        exact ⟨he,ht⟩
    rw [E]
    exact (prefixBorel M.L hc D a).compl.subtype_image
      (hA.compl.preimage (Measurable.of_eval (fun j=>(hC j).1)))
  have hS {x y : ActualDiagram M} : Bad x y→Bad y x := by
    rintro ⟨he,ht⟩
    let hr : ¬ActualPrefix M a y x := fun h=>he ((prefixEquivalence M.L hc D a).symm h)
    have e : C ⟨(x,y),he⟩=C ⟨(y,x),hr⟩ := by
      funext j
      exact (hC j).2.2 _ _ rfl rfl
    exact ⟨hr,fun hm=>ht (e.symm ▸ hm)⟩
  have hAnalytic : AnalyticSet (range g) := by
    simpa only [image_univ] using MeasurableSet.univ.analyticSet_image mg
  have ind : ∀ x∈range g,∀ y∈range g,¬Bad x y := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ⟨hR,hT⟩
    exact hT (good ⟨(x,y),fun h=>hR ((rg x y).mp h)⟩)
  obtain ⟨B,mB,sB,hInd⟩ := printedAnalytic_independent_borel_hull hB hS hAnalytic ind
  exact ⟨B,qr,mB,⟨g,mg,sB,rg⟩,fun p hx hy=>by
    by_contra e
    exact hInd p.1.1 hx p.1.2 hy ⟨p.2,e⟩⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedJointPairColors_from_reduction
