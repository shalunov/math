import IUEndJointColorDegree1872

universe u v w z f s x p m t q k k₀
namespace InvariantsUniversality.Chapter18
open Ordinal Order Set Function MeasureTheory MeasurableSpace Topology
open Chapter4 Chapter4.Interval Chapter4.Interval.DegreeOrdinal Chapter4.FiberTests
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical Topology ENNReal
noncomputable section

set_option maxHeartbeats 3600000

/-- No choice of a residual schedule or Cantor normal form is an
extra premise: they are fixed internally from the given ordinals. -/
theorem canonical_printed_joint_color_degree_18_7_2
    {a b : Ordinal.{u}} (ca : Countable (Iio a)) (ha : 0<a) (L : LadderSystem.{u})
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X] (F : Setoid X)
    (hE : Chapter1.Reduces (FS L a).rel F.r ∧ Chapter1.Reduces F.r (FS L a).rel)
    {J : Type v} [Countable J] {I : Type z} {Y : I→Type*}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hr : ∀ i y,Q i y y) (U : Set J)
    (hb : 0<b) (hbd : b≤ResidualCut a (instantiatedPrintedIntervalTheorem a ca).L S T Q U) :
    let A₀ := instantiatedPrintedIntervalTheorem a ca
    let d := ResidualCut a A₀.L S T Q U
    let cd := countableOrdinalDown ca (residualCut_le_height (a:=a) A₀.L S T Q hr U)
    let cb := countableOrdinalDown cd hbd
    let A := Classical.choice (degreeCNF_exists d)
    let M := instantiatedPrintedIntervalTheorem b cb
    let N := instantiatedPrintedIntervalTheorem d cd
    (∀ K : J→Setoid X,(∀ i,AnalyticBorelGraph (K i).r)→(∀ i x y,F.r x y→(K i).r x y)→
      Chapter1.satisfiesKernelRules S T Q (fun i=>(K i).r) →
      ∃ P : JointColorCopy N F K U,JointColorRefinements.{u,v,w,f,s} A M N P) ∧
    (∃ K : J→Setoid X,(∀ i,MeasurableSet {p : X×X | (K i).r p.1 p.2}) ∧
      (∀ i x y,F.r x y→(K i).r x y) ∧ Chapter1.satisfiesKernelRules S T Q (fun i=>(K i).r) ∧
      JointColorSharpness A M F K U) := by
  let A₀ := instantiatedPrintedIntervalTheorem a ca
  let d := ResidualCut a A₀.L S T Q U
  let cd := countableOrdinalDown ca (residualCut_le_height (a:=a) A₀.L S T Q hr U)
  let cb := countableOrdinalDown cd hbd
  have e : Chapter1.Reduces (FS A₀.L a).rel F.r ∧ Chapter1.Reduces F.r (FS A₀.L a).rel :=
    ⟨Chapter1.Reduces.trans (fsChangeLadders A₀.L L a ca) hE.1,
      hE.2.trans (fsChangeLadders L A₀.L a ca)⟩
  exact printed_joint_color_degree_18_7_2 ca ha A₀ F e S T Q hr U rfl cd cb hb hbd
    (Classical.choice (degreeCNF_exists d)) (instantiatedPrintedIntervalTheorem b cb)
    (instantiatedPrintedIntervalTheorem d cd)

/-- Exact fixed-answer arm of 18.7.2, with direct use of the four
printed solution contracts on the original X. The colors are read
on a later physical subcopy of the displayed one, at those same
palettes. Neither larger cut indices nor unrequested observations
are added. -/
theorem printed_joint_color_degree_18_7_2_with_fixed_solutions
    {a d b : Ordinal.{u}} (ca : Countable (Iio a)) (ha : 0<a)
    (A₀ : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X] (F : Setoid X)
    (forward : Chapter1.Reduces (FS A₀.L a).rel F.r)
    {J : Type v} [Countable J] {I : Type z} {Y : I→Type*}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (U : Set J)
    (hd : d=ResidualCut a A₀.L S T Q U)
    (cd : Countable (Iio d)) (cb : Countable (Iio b)) (hb : 0<b) (hbd : b≤d)
    (Cnf : DegreeCNF d) (M : InstantiatedPrintedIntervalTheorem b) (N₀ : InstantiatedPrintedIntervalTheorem d)
    (K : J→Setoid X) (Ka : ∀ i,AnalyticBorelGraph (K i).r)
    (coarser : ∀ i x y,F.r x y→(K i).r x y)
    (rules : Chapter1.satisfiesKernelRules S T Q (fun i=>(K i).r))
    {N : Type x} [Countable N] (obsNative : N→U)
    (A : Chapter1.Common.Problem.{x,f,f,p}
      (fun _ : N=>X) (fun i=>(K (obsNative i)).r) (fun _=>id))
    (hLocal : A.Local F.r (endMenuLiftedFS.{u,f} N₀.L d).r)
    {P : Type m} [Countable P] (obsLaw : P→U)
    (tasks : P→LocalExperiment X F)
    (control : ∀ j y,∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ x,(K (obsLaw j)).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val R)=(⨆ q : C,q.val.val R))
    {C : Type t} [Countable C] (obsCompact : C→U)
    (Compact : let := upgradeStandardBorel X
      ∀ i : C,EndExactCompactField.{f,p,q} F (K (obsCompact i)))
    {Marks : Type*} (obsMark : Marks→U)
    (Event : Marks→X→Set FairTape)
    (mEvent : ∀ i,MeasurableSet {p : X×FairTape | p.2∈Event i p.1})
    (hEvent : ∀ i x y,(K (obsMark i)).r x y → Event i x=Event i y) :
    let := upgradeStandardBorel X
    ∃ (g : JointColorCopy N₀ F K U) (answer : ∀ i,A.Answer i)
      (p : ∀ j,Measure (tasks j).Space)
      (d : ∀ i,(Compact i).space (Quotient.mk (K (obsCompact i)) g.center) |>.carrier),
      (∀ i z,answer i∈A.good i (g.map z)) ∧
      (∀ j,p j∈(tasks j).Q) ∧
      (∀ j z,p j (JointSection (tasks j).S (g.map z))=⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S (g.map z))) ∧
      (∀ i z v,
        (Compact i).c (Quotient.mk _ g.center) (g.map z) v ≤ (Compact i).g (Quotient.mk _ g.center) (g.map z) v (d i)) ∧
      (∀ i z,EndExactSameMarkedPresentation.{f,k,k₀} (Event i) (mEvent i) (g.map z) g.center) ∧
      JointColorRefinements.{u,v,w,f,s} Cnf M N₀ g := by
  let := upgradeStandardBorel X
  obtain ⟨W⟩ := jointColor_copy_at_residual ca ha A₀ F forward S T Q U d hd cd (hb.trans_le hbd)
    N₀ K Ka coarser rules
  obtain ⟨g,ans,p,val,hAns,pok,opt,quota,mark⟩ :=
    jointColor_fix_native_requirements_in_U cd (hb.trans_le hbd) N₀ W
      obsNative A hLocal obsLaw tasks control obsCompact Compact obsMark Event mEvent hEvent
  exact ⟨g,ans,p,val,hAns,pok,opt,quota,mark,
    jointColorRefinements_on_any_copy Cnf M N₀ cb cd hb hbd g⟩

end
end InvariantsUniversality.Chapter18

#print axioms InvariantsUniversality.Chapter18.canonical_printed_joint_color_degree_18_7_2
#print axioms InvariantsUniversality.Chapter18.printed_joint_color_degree_18_7_2_with_fixed_solutions
