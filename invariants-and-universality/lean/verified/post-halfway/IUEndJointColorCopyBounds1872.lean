import IUEndJointColorActualKernel1872

universe u v w z f s
namespace InvariantsUniversality.Chapter18
open Ordinal Order Set Function MeasureTheory MeasurableSpace
open Chapter4 Chapter4.Interval Chapter4.Interval.DegreeOrdinal Chapter4.FiberTests
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 2800000

structure JointColorCopy {b : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem b)
    {X : Type f} [MeasurableSpace X] (E : Setoid X)
    {J : Type v} (K : J→Setoid X) (U : Set J) where
  center : X
  map : ActualDiagram M→X
  borel : Measurable map
  rel : ∀ x y,ActualPrefix M b x y↔E.r (map x) (map y)
  joint : ∀ j∈U,∀ x,(K j).r center (map x)

namespace JointColorCopy

def comp {b d : Ordinal.{u}} {M : InstantiatedPrintedIntervalTheorem b}
    {N : InstantiatedPrintedIntervalTheorem d}
    {X : Type f} [MeasurableSpace X] {E : Setoid X}
    {J : Type v} {K : J→Setoid X} {U : Set J}
    (P : JointColorCopy N E K U)
    (f : ActualDiagram M→ActualDiagram N) (mf : Measurable f)
    (h : ∀ x y,ActualPrefix M b x y↔ActualPrefix N d (f x) (f y)) :
    JointColorCopy M E K U :=
  ⟨P.center,P.map∘f,P.borel.comp mf,fun x y=>(h x y).trans (P.rel _ _),
    fun j hj x=>P.joint j hj (f x)⟩

def colors {b : Ordinal.{u}} {M : InstantiatedPrintedIntervalTheorem b}
    {X : Type f} [MeasurableSpace X] {E : Setoid X}
    {J : Type v} {K : J→Setoid X} {U : Set J} {C : Type*}
    (P : JointColorCopy M E K U) (c : JointColorPair E.r→C) : Set C :=
  range (c∘jointColorPairMap P.map P.rel)

end JointColorCopy

/-- The same actual conditional-class theorem at the requested U only.
There is no forced agreement outside U, not even for the color copy. -/
theorem jointColor_copy_at_residual {a : Ordinal.{u}} (ca : Countable (Iio a)) (ha : 0<a)
    (N : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (F : Setoid X) (forward : Chapter1.Reduces (FS N.L a).rel F.r)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (U : Set J)
    (d : Ordinal.{u}) (hd : d=ResidualCut a N.L S T Q U)
    (cd : Countable (Iio d)) (pos : 0<d) (M : InstantiatedPrintedIntervalTheorem d)
    (K : J→Setoid X) (hKa : ∀ j,AnalyticBorelGraph (K j).r)
    (coarser : ∀ j x y,F.r x y→(K j).r x y)
    (hRule : Chapter1.satisfiesKernelRules S T Q (fun j=>(K j).r)) :
    Nonempty (JointColorCopy M F K U) := by
  let := upgradeStandardBorel X
  have hK : Chapter1.AnalyticCoarsenings F.r (fun j=>(K j).r) :=
    ⟨hKa,fun j=>(K j).iseqv,coarser⟩
  obtain ⟨x,read⟩ := actual_conditional_lower_of_canonization ca ha N F.r S T Q
    (actual_analytic_canonization_of_411 ca ha N) forward U (fun j=>(K j).r) hK hRule
  rw [←hd,IntervalCode,ite_eq_right pos.ne'] at read
  have hD : Chapter1.Reduces (ActualPrefix M d) (FS M.L d).rel :=
    (M.initial d pos le_rfl).2
  have hL : Chapter1.Reduces (FS M.L d).rel (FS N.L d).rel := fsChangeLadders M.L N.L d cd
  obtain ⟨p,mp,rp⟩ := Chapter1.Reduces.trans hD (Chapter1.Reduces.trans hL read)
  exact ⟨⟨x,fun z=>(p z).val,measurable_subtype_coe.comp mp,rp,fun j hj z=>(p z).2 j hj⟩⟩

theorem jointColor_copy_finite_palette {b d : Ordinal.{u}}
    (A : DegreeCNF d) (M : InstantiatedPrintedIntervalTheorem b)
    (N : InstantiatedPrintedIntervalTheorem d)
    (cb : Countable (Rank b)) (cd : Countable (Rank d)) (hb : 0<b) (hbd : b≤d)
    {X : Type f} [MeasurableSpace X] {F : Setoid X}
    {J : Type v} {K : J→Setoid X} {U : Set J}
    (P : JointColorCopy N F K U)
    {C : Type s} [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (c : JointColorPair F.r→C) (hc : JointColorValid F.r c) :
    ∃ (f : ActualDiagram M→ActualDiagram N) (mf : Measurable f)
      (rel : ∀ x y,ActualPrefix M b x y↔ActualPrefix N d (f x) (f y)),
      PrintedAtMost (printedDegreeFormula A b) ((P.comp f mf rel).colors c) := by
  let _ : Fintype C := Fintype.ofFinite C
  let C' := ULift.{u+1} (Fin (Fintype.card C))
  let code : C≃C' := (Fintype.equivFin C).trans Equiv.ulift.symm
  let _ : MeasurableSpace C' := ⊤
  let _ : DiscreteMeasurableSpace C' := ⟨fun _=>trivial⟩
  let c' : PrintedInequivalentPair (printedDiagramSpec N.schedule)→C' :=
    code∘c∘jointColorPairMap P.map P.rel
  have h0 := jointColorValid_pull hc P.map P.borel P.rel
  have hc' : PrintedPairColoringValid N c' :=
    ⟨(Measurable.of_discrete (f:=code)).comp h0.1,
      fun p q h₁ h₂=>congrArg code (h0.2.1 p q h₁ h₂),
      fun p q h₁ h₂=>congrArg code (h0.2.2 p q h₁ h₂)⟩
  have hbound := (printed_pair_degree_4_5_4_finite_palette A M N cb cd hb hbd
    (printedDegreeFormula A b)).mpr le_rfl
  obtain ⟨B,_,⟨f,mf,hB,rel⟩,t,ht,contain⟩ := hbound C' c' hc'
  refine ⟨f,mf,rel,t.image code.symm,Finset.card_image_le.trans ht,?_⟩
  rintro y ⟨p,rfl⟩
  let r := printedReductionPair N (ActualPrefix M b) f rel p
  have hz := contain r (hB (mem_range_self p.1.1)) (hB (mem_range_self p.1.2))
  exact Finset.mem_image.mpr ⟨c' r,hz,code.symm_apply_apply _⟩

/-- Keep the exact countable simultaneous palette, not just one
separately chosen copy per Borel color. -/
theorem jointColor_copy_standard_countable {b d : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem d)
    (cb : Countable (Rank b)) (cd : Countable (Rank d)) (hb : 0<b) (hbd : b≤d)
    {X : Type f} [MeasurableSpace X] {F : Setoid X}
    {J : Type v} {K : J→Setoid X} {U : Set J}
    (P : JointColorCopy N F K U)
    {L : Type w} [Countable L] {C : L→Type s}
    [∀ i,MeasurableSpace (C i)] [∀ i,StandardBorelSpace (C i)]
    (c : ∀ i,JointColorPair F.r→C i) (hc : ∀ i,JointColorValid F.r (c i)) :
    ∃ (f : ActualDiagram M→ActualDiagram N) (mf : Measurable f)
      (rel : ∀ x y,ActualPrefix M b x y↔ActualPrefix N d (f x) (f y)),
      ((P.comp f mf rel).colors (fun p i=>c i p)).Countable := by
  let q (i : L) : PrintedInequivalentPair (printedDiagramSpec N.schedule)→C i :=
    c i∘jointColorPairMap P.map P.rel
  have hq (i : L) : PrintedPairColoringValid N (q i) :=
    jointColorValid_pull (hc i) P.map P.borel P.rel
  obtain ⟨B,Z,_,ct,⟨f,mf,hB,rel⟩,contain⟩ :=
    printed_pair_degree_4_5_4_joint_countable M N cb cd hb hbd q hq
  refine ⟨f,mf,rel,ct.mono ?_⟩
  rintro _ ⟨p,rfl⟩
  let r := printedReductionPair N (ActualPrefix M b) f rel p
  exact contain r (hB (mem_range_self p.1.1)) (hB (mem_range_self p.1.2))

theorem jointColor_copy_standard_finite {m n : ℕ} (hm : 0<m) (hmn : m≤n)
    (M : InstantiatedPrintedIntervalTheorem (m : Ordinal.{u}))
    (N : InstantiatedPrintedIntervalTheorem (n : Ordinal.{u}))
    {X : Type f} [MeasurableSpace X] {F : Setoid X}
    {J : Type v} {K : J→Setoid X} {U : Set J} (P : JointColorCopy N F K U)
    {L : Type w} [Countable L] {C : L→Type s}
    [∀ i,MeasurableSpace (C i)] [∀ i,StandardBorelSpace (C i)]
    (c : ∀ i,JointColorPair F.r→C i) (hc : ∀ i,JointColorValid F.r (c i)) :
    ∃ (f : ActualDiagram M→ActualDiagram N) (mf : Measurable f)
      (rel : ∀ x y,ActualPrefix M (m:Ordinal.{u}) x y↔ActualPrefix N (n:Ordinal.{u}) (f x) (f y)),
      PrintedAtMost (2*m+(2*m-n-1)) ((P.comp f mf rel).colors (fun p i=>c i p)) := by
  let q (i : L) : PrintedInequivalentPair (printedDiagramSpec N.schedule)→C i :=
    c i∘jointColorPairMap P.map P.rel
  have hq (i : L) : PrintedPairColoringValid N (q i) := jointColorValid_pull (hc i) P.map P.borel P.rel
  obtain ⟨B,_,⟨f,mf,hB,rel⟩,t,ht,contain⟩ := printed_pair_degree_4_5_4_finite_joint hm hmn M N q hq
  refine ⟨f,mf,rel,t,ht,?_⟩
  rintro _ ⟨p,rfl⟩
  let r := printedReductionPair N (ActualPrefix M (m:Ordinal.{u})) f rel p
  exact contain r (hB (mem_range_self p.1.1)) (hB (mem_range_self p.1.2))

theorem jointColor_copy_standard_infinite_finite {d : Ordinal.{u}} {m : ℕ}
    (hm : 0<m) (hd : ω≤d)
    (M : InstantiatedPrintedIntervalTheorem (m : Ordinal.{u}))
    (N : InstantiatedPrintedIntervalTheorem d) (cd : Countable (Rank d))
    {X : Type f} [MeasurableSpace X] {F : Setoid X}
    {J : Type v} {K : J→Setoid X} {U : Set J} (P : JointColorCopy N F K U)
    {L : Type w} [Countable L] {C : L→Type s}
    [∀ i,MeasurableSpace (C i)] [∀ i,StandardBorelSpace (C i)]
    (c : ∀ i,JointColorPair F.r→C i) (hc : ∀ i,JointColorValid F.r (c i)) :
    ∃ (f : ActualDiagram M→ActualDiagram N) (mf : Measurable f)
      (rel : ∀ x y,ActualPrefix M (m:Ordinal.{u}) x y↔ActualPrefix N d (f x) (f y)),
      PrintedAtMost (2*m) ((P.comp f mf rel).colors (fun p i=>c i p)) := by
  let q (i : L) : PrintedInequivalentPair (printedDiagramSpec N.schedule)→C i :=
    c i∘jointColorPairMap P.map P.rel
  have hq (i : L) : PrintedPairColoringValid N (q i) := jointColorValid_pull (hc i) P.map P.borel P.rel
  obtain ⟨B,_,⟨f,mf,hB,rel⟩,t,ht,contain⟩ :=
    printed_pair_degree_4_5_4_infinite_finite_joint hm hd M N cd q hq
  refine ⟨f,mf,rel,t,ht,?_⟩
  rintro _ ⟨p,rfl⟩
  let r := printedReductionPair N (ActualPrefix M (m:Ordinal.{u})) f rel p
  exact contain r (hB (mem_range_self p.1.1)) (hB (mem_range_self p.1.2))

end
end InvariantsUniversality.Chapter18

#print axioms InvariantsUniversality.Chapter18.jointColor_copy_at_residual
#print axioms InvariantsUniversality.Chapter18.jointColor_copy_finite_palette
#print axioms InvariantsUniversality.Chapter18.jointColor_copy_standard_countable
#print axioms InvariantsUniversality.Chapter18.jointColor_copy_standard_finite
#print axioms InvariantsUniversality.Chapter18.jointColor_copy_standard_infinite_finite
