import IUEndExactPrintedFourProblems

open Set Function Ordinal Order MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section
universe u v w z f k k₀ m x p q t mm

/-- Quantification over all permitted actual families. The existence of a
joint class for indices with no tasks is not put into this conclusion.
The compact answers retain the original selected native fiber; the marked
answers have a common literal presentation and the identity on its records. -/
def EndExactEveryPermittedFixed
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (F : Setoid X) : Prop :=
  ∀ (K : J→Setoid X) (_hKa : ∀ j,AnalyticBorelGraph (K j).r)
    (_hKc : ∀ j x y,F.r x y → (K j).r x y)
    (_hRule : Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r))
    {N : Type (max x v)} [Countable N] (obsNative : N→J)
    (A : Chapter1.Common.Problem.{max x v,f,f,p}
      (fun _ : N=>X) (fun i=>(K (obsNative i)).r) (fun _=>id))
    (_hLocal : A.Local F.r (endMenuLiftedFS.{u,f}
      (instantiatedPrintedIntervalTheorem b (countableOrdinalDown hc hb)).L b).r)
    {P : Type m} [Countable P] (obsLaw : P→J)
    (tasks : P→LocalExperiment.{f,m} X F)
    (_control : ∀ j y,∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ x,(K (obsLaw j)).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val R)=(⨆ q : C,q.val.val R))
    {C : Type t} [Countable C] (obsCompact : C→J)
    (Compact : let := upgradeStandardBorel X
      ∀ i : C,EndExactCompactField.{f,p,q} F (K (obsCompact i)))
    {Marks : Type mm} (obsMark : Marks→J)
    (Event : Marks→X→Set FairTape)
    (_mEvent : ∀ i,MeasurableSet {p : X×FairTape | p.2∈Event i p.1})
    (_hEvent : ∀ i x y,(K (obsMark i)).r x y → Event i x=Event i y) ,
    let := upgradeStandardBorel X
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ g : Diagram D→X,Measurable g ∧ (∀ x y,Prefix D b x y ↔ F.r (g x) (g y)) ∧
      (∀ i,∃ answer : A.Answer i,∀ z,answer∈A.good i (g z)) ∧
      (∀ j,∃ p∈(tasks j).Q,∀ z,p (JointSection (tasks j).S (g z))=
        ⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S (g z))) ∧
      (∀ i,∃ (c : Quotient (K (obsCompact i))) (d : (Compact i).space c |>.carrier),
        ∀ z,Quotient.mk (K (obsCompact i)) (g z)=c ∧
          ∀ v,(Compact i).c c (g z) v≤(Compact i).g c (g z) v d) ∧
      ∀ i,∃ fixed : X,∀ z,EndExactSameMarkedPresentation.{f,k,k₀} (Event i) (_mEvent i) (g z) fixed

set_option maxHeartbeats 2400000 in
/-- The main printed biconditional with one reduction for all four task
types. The direct converse uses permitted native tests, asking for the
label of each control class and imposing no tasks of the other types. -/
theorem printed_endExact_full_iff
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r ∧
      Chapter1.Reduces F.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel) :
    (∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a) ↔
      EndExactEveryPermittedFixed.{u,v,w,z,f,k,k₀,m,x,p,q,t,mm} hc hb S T Q F := by
  let hcB := countableOrdinalDown hc hb
  let M := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec M.schedule
  constructor
  · intro hcut K hKa hKc hRule N _ obsNative A hLocal P _ obsLaw tasks ctrl C _ obsCompact Compact
      Marks obsMark Event mEvent hEvent
    let := upgradeStandardBorel X
    obtain ⟨center,g,ans,p,d,mg,rel,cl,hN,pQ,hO,hQuota,hM⟩ :=
      endExact_printed_passing_all_four hc hb₀ hb S T Q hQ F hE.1 hcut K hKa hKc hRule
        obsNative A hLocal obsLaw tasks ctrl obsCompact Compact obsMark Event mEvent hEvent
    refine ⟨g,mg,rel,fun i=>⟨ans i,hN i⟩,fun j=>⟨p j,pQ j,hO j⟩,?_,fun i=>⟨center,hM i⟩⟩
    intro i
    refine ⟨Quotient.mk _ center,d i,fun z=>⟨?_,hQuota i z⟩⟩
    exact Quotient.sound ((K (obsCompact i)).symm (cl (obsCompact i) z))
  · intro everything
    by_contra hbad
    let := upgradeStandardBorel X
    obtain ⟨r₀,_,_⟩ := hE.1
    let _ : Nonempty X := ⟨r₀ (FS (instantiatedPrintedIntervalTheorem a hc).L a).point⟩
    obtain ⟨K,mK,hK,hRule,no⟩ := endMenu_ordinal_failure_kernels hc hb₀ hb S T Q hQ F hE.2 hbad
    let G := endMenuLiftedFS.{u,f} M.L b
    let Z := ULift.{f} (FS M.L b).carrier
    let _ : Nonempty Z := ⟨ULift.up (FS M.L b).point⟩
    let J₀ := ULift.{x} J
    have localToFixed : Chapter1.Common.EveryProblemFixed.{max x v,f,f,f,p}
        (fun _ : J₀=>X) F.r G.r (fun i=>(K i.down).r) (fun _=>id) := by
      intro A hA
      obtain ⟨g,mg,hg,ha,_,_,_⟩ := everything K (fun j=>(mK j).analyticSet) hK hRule
        ULift.down A hA
        (fun i : PEmpty=>i.elim) (fun i=>i.elim) (fun i=>i.elim)
        (fun i : PEmpty=>i.elim) (fun i=>i.elim)
        (fun i : PEmpty=>i.elim) (fun i=>i.elim) (fun i=>i.elim) (fun i=>i.elim)
      obtain ⟨r,mr,hr⟩ := (M.initial b hb₀ le_rfl).1
      refine ⟨g∘r∘ULift.down,⟨mg.comp (mr.comp measurable_down),?_⟩,?_⟩
      · intro x y
        exact (hr x.down y.down).trans (hg _ _)
      · intro i
        obtain ⟨answer,hans⟩ := ha i
        exact ⟨answer,fun z=>hans (r z.down)⟩
    have fibers := Chapter1.Common.singleton_fiber
      (fun i : J₀=>(K i.down).iseqv)
      (Chapter1.Common.singletons_of_everyProblemFixed (fun i : J₀=>(K i.down).iseqv) localToFixed)
    obtain ⟨g,hg,hClass⟩ := fibers
    obtain ⟨outD,mOut,hOut⟩ := (M.initial b hb₀ le_rfl).2
    let r := g∘ULift.up∘outD
    apply no
    refine ⟨r,hg.1.comp (measurable_up.comp mOut),fun x y=>(hOut x y).trans (hg.2 _ _),?_⟩
    intro i x y
    obtain ⟨center,hC⟩ := hClass (ULift.up i)
    exact (K i).trans (hC (ULift.up (outD x))) ((K i).symm (hC (ULift.up (outD y))))

#print axioms printed_endExact_full_iff
end
end InvariantsUniversality.Chapter18
