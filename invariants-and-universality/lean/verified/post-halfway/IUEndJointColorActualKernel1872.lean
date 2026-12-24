import IUEndJointColorTailReflection1872
import IUEndExactPrintedFourProblems

universe u v w z f
namespace InvariantsUniversality.Chapter18
open Ordinal Order Set Function MeasureTheory MeasurableSpace
open Chapter4 Chapter4.Interval Chapter4.FiberTests BankSharpness
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 2400000

abbrev JointColorPair {X : Type*} (E : Chapter1.Relation X) :=
  {p : X×X // ¬E p.1 p.2}

def JointColorValid {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    (E : Chapter1.Relation X) (c : JointColorPair E→C) : Prop :=
  Measurable c ∧
    (∀ (p q : JointColorPair E),E p.1.1 q.1.1→E p.1.2 q.1.2→c p=c q) ∧
    ∀ (p q : JointColorPair E),p.1.1=q.1.2→p.1.2=q.1.1→c p=c q

def jointColorPairMap {X Y : Type*} {E : Chapter1.Relation X} {F : Chapter1.Relation Y}
    (f : X→Y) (rel : ∀ x y,E x y↔F (f x) (f y))
    (p : JointColorPair E) : JointColorPair F :=
  ⟨(f p.1.1,f p.1.2),fun h=>p.2 ((rel _ _).mpr h)⟩

theorem jointColorPairMap_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Chapter1.Relation X} {F : Chapter1.Relation Y}
    (f : X→Y) (mf : Measurable f) (rel : ∀ x y,E x y↔F (f x) (f y)) :
    Measurable (jointColorPairMap f rel) :=
  (((mf.comp measurable_fst).prodMk (mf.comp measurable_snd)).comp measurable_subtype_coe).subtype_mk

theorem jointColorValid_pull {X Y C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
    {E : Chapter1.Relation X} {F : Chapter1.Relation Y} {c : JointColorPair F→C}
    (hc : JointColorValid F c)
    (f : X→Y) (mf : Measurable f) (rel : ∀ x y,E x y↔F (f x) (f y)) :
    JointColorValid E (c∘jointColorPairMap f rel) :=
  ⟨hc.1.comp (jointColorPairMap_measurable f mf rel),
    fun _ _ h k=>hc.2.1 _ _ ((rel _ _).mp h) ((rel _ _).mp k),
    fun _ _ h k=>hc.2.2 _ _ (congrArg f h) (congrArg f k)⟩

def jointColorActualKernel {a : Ordinal.{u}} (N : InstantiatedPrintedIntervalTheorem a)
    (ca : Countable (Rank a)) {X : Type f} (p : X→ActualDiagram N) (t : Ordinal.{u}) :
    Setoid X :=
  ⟨fun x y=>ActualPrefix N t (p x) (p y),
    (prefixEquivalence N.L ca (printedDiagramSpec N.schedule) t).comap p⟩

/-- The sharp family is the admissible *raw* prefix family pulled back
to E. Keeping these actual prefixes lets the lower palette operate on
original diagrams, rather than invoking just a degree upper bound. -/
theorem jointColorActualKernel_rules {a : Ordinal.{u}} (N : InstantiatedPrintedIntervalTheorem a)
    (ca : Countable (Rank a))
    {X : Type f} [MeasurableSpace X] {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)]
    (E : Chapter1.Relation X) (p : X→ActualDiagram N) (mp : Measurable p)
    (red : ∀ x y,E x y↔ActualPrefix N a (p x) (p y))
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (j : J→Ordinal.{u}) (hj : CutAdmissible (a:=a) N.L S T Q j) :
    let K := fun i=>jointColorActualKernel N ca p (j i)
    (∀ i,MeasurableSet {p : X×X | (K i).r p.1 p.2}) ∧
    (∀ i x y,E x y→(K i).r x y) ∧
    Chapter1.satisfiesKernelRules S T Q (fun i=>(K i).r) ∧
    ∀ U x y,Chapter1.joint (fun i=>(K i).r) U x y↔
      ActualPrefix N (Chapter1.cut j U) (p x) (p y) := by
  let K (i : J) := jointColorActualKernel N ca p (j i)
  have compare (U : Set J) (x y : X) :
      Chapter1.joint (fun i=>(K i).r) U x y↔ActualPrefix N (Chapter1.cut j U) (p x) (p y) := by
    change Chapter1.joint (fun i=>ActualPrefix N (j i)) U (p x) (p y) ↔ _
    rw [Chapter1.prefix_joint (actualPrefixChain N) hj.1 U]
  refine ⟨?_,fun i x y h=>(actualPrefixChain N).decreasing (hj.1 i) le_rfl ((red _ _).mp h),?_,compare⟩
  · intro i
    exact ((mp.comp measurable_fst).prodMk (mp.comp measurable_snd))
      (prefixBorel N.L ca (printedDiagramSpec N.schedule) (j i))
  · intro i x
    exact (pullbackRestriction p mp (compare (S i)) (compare (T i)) x).trans
      (((actualClassMaximum ca N (Chapter1.cut j (S i)) (Chapter1.cut j (T i))
        (Chapter1.cut_le_height hj.1 (T i))).1 (p x)).trans (hj.2 i))

/-- The literal palette on E: its reverse reduction is fixed once and
the first-difference symbols below the chosen prefix cut are sent to
an arbitrary default. -/
def jointShiftedColor {a u₀ : Ordinal.{u}} (N : InstantiatedPrintedIntervalTheorem a)
    (hu : u₀≤a) {X C : Type*} {E : Chapter1.Relation X}
    (p : X→ActualDiagram N) (red : ∀ x y,E x y↔ActualPrefix N a (p x) (p y))
    (default : C) (c : PrintedPairSymbols (a-u₀)→C) : JointColorPair E→C :=
  shiftedJointSymbolColor hu default c ∘ printedPairSymbol N.schedule ∘ printedReductionPair N E p red

theorem jointShiftedColor_valid {a u₀ : Ordinal.{u}} (N : InstantiatedPrintedIntervalTheorem a)
    (ca : Countable (Rank a)) (hu : u₀≤a)
    {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {E : Chapter1.Relation X}
    (p : X→ActualDiagram N) (mp : Measurable p) (red : ∀ x y,E x y↔ActualPrefix N a (p x) (p y))
    (default : C) (c : PrintedPairSymbols (a-u₀)→C) :
    JointColorValid E (jointShiftedColor N hu p red default c) := by
  have hx : JointColorValid (ActualPrefix N a) (printedPairSymbol N.schedule) :=
    ⟨printedPairSymbol_measurable N.schedule ca,printedPairSymbol_invariance N.schedule ca,
      printedPairSymbol_symm N.schedule ca⟩
  have h := jointColorValid_pull hx p mp red
  let z := shiftedJointSymbolColor hu default c
  exact ⟨(Measurable.of_discrete (f:=z)).comp h.1,
    fun _ _ h₁ h₂=>congrArg z (h.2.1 _ _ h₁ h₂),fun _ _ h₁ h₂=>congrArg z (h.2.2 _ _ h₁ h₂)⟩

theorem jointShiftedColor_forces {a b u₀ : Ordinal.{u}} (N : InstantiatedPrintedIntervalTheorem a)
    (ca : Countable (Rank a)) (hu : u₀≤a) (M : InstantiatedPrintedIntervalTheorem b)
    (cb : Countable (Rank b)) (hb : 0<b)
    {X C : Type*} [MeasurableSpace X] {E : Chapter1.Relation X}
    (p : X→ActualDiagram N) (mp : Measurable p) (red : ∀ x y,E x y↔ActualPrefix N a (p x) (p y))
    (default : C) (c : PrintedPairSymbols (a-u₀)→C)
    (g : ActualDiagram M→X) (mg : Measurable g)
    (rel : ∀ x y,ActualPrefix M b x y↔E (g x) (g y))
    (common : ∀ x y,ActualPrefix N u₀ (p (g x)) (p (g y))) :
    ∃ U : Set (Rank (a-u₀)),Nonempty (U ≃o Rank b) ∧
      c '' PrintedForcedAlphabet U⊆range (jointShiftedColor N hu p red default c ∘ jointColorPairMap g rel) := by
  let rc (x y : ActualDiagram M) := (rel x y).trans (red (g x) (g y))
  exact shifted_joint_copy_colors hu M N cb ca hb (p∘g) (mp.comp mg) rc common default c

end
end InvariantsUniversality.Chapter18

#print axioms InvariantsUniversality.Chapter18.jointColorActualKernel_rules
#print axioms InvariantsUniversality.Chapter18.jointShiftedColor_forces
