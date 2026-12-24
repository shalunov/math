import IUEndJointColorCopyBounds1872
import IUEndExactPrintedFourProblems

universe u v f x p m t q k k₀
namespace InvariantsUniversality.Chapter18
open Ordinal Order Set Function MeasureTheory MeasurableSpace Topology
open Chapter4 Chapter4.Interval Chapter4.FiberTests
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical Topology ENNReal
noncomputable section

set_option maxHeartbeats 3750000

/-- Fix all original physical answer roles on an already chosen
joint-class J_b-copy. Only requested indices in U are constrained;
the original data, including classwise rather than global compact-quota
incidence, is not replaced by scalar palettes. -/
theorem jointColor_fix_native_requirements_in_U
    {b : Ordinal.{u}} (hcB : Countable (Iio b)) (hb₀ : 0<b)
    (M : InstantiatedPrintedIntervalTheorem b)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} {F : Setoid X} {K : J→Setoid X} {U : Set J}
    (before : JointColorCopy M F K U)
    {N : Type x} [Countable N] (obsNative : N→U)
    (A : Chapter1.Common.Problem.{x,f,f,p}
      (fun _ : N=>X) (fun i=>(K (obsNative i)).r) (fun _=>id))
    (hLocal : A.Local F.r (endMenuLiftedFS.{u,f} M.L b).r)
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
    ∃ (g : JointColorCopy M F K U) (answer : ∀ i,A.Answer i)
      (p : ∀ j,Measure (tasks j).Space)
      (d : ∀ i,(Compact i).space (Quotient.mk (K (obsCompact i)) g.center) |>.carrier),
      (∀ i z,answer i∈A.good i (g.map z)) ∧
      (∀ j,p j∈(tasks j).Q) ∧
      (∀ j z,p j (JointSection (tasks j).S (g.map z))=⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S (g.map z))) ∧
      (∀ i z v,
        (Compact i).c (Quotient.mk _ g.center) (g.map z) v ≤ (Compact i).g (Quotient.mk _ g.center) (g.map z) v (d i)) ∧
      ∀ i z,EndExactSameMarkedPresentation.{f,k,k₀} (Event i) (mEvent i) (g.map z) g.center := by
  let := upgradeStandardBorel X
  let D := printedDiagramSpec M.schedule
  let G := endMenuLiftedFS.{u,f} M.L b
  let Z := ULift.{f} (FS M.L b).carrier
  let _ : Nonempty Z := ⟨ULift.up (FS M.L b).point⟩
  let _ : StandardBorelSpace (FS M.L b).carrier := fsStandard M.L b
  let := upgradeStandardBorel (FS M.L b).carrier
  let _ : PolishSpace Z := (Homeomorph.ulift : Z ≃ₜ (FS M.L b).carrier).isClosedEmbedding.polishSpace
  let _ : BorelSpace Z := inferInstanceAs (BorelSpace (ULift.{f} (FS M.L b).carrier))
  have hGb : MeasurableSet {p : Z×Z | G.r p.1 p.2} :=
    ((measurable_down.comp measurable_fst).prodMk (measurable_down.comp measurable_snd)) (fsBorel M.L b)
  let center := before.center
  let g := before.map
  have mg := before.borel
  have hg := before.rel
  obtain ⟨inD,minD,hinD⟩ := (M.initial b hb₀ le_rfl).1
  obtain ⟨outD,moutD,houtD⟩ := (M.initial b hb₀ le_rfl).2
  let R : BorelRelCopy G F :=
    ⟨g∘inD∘ULift.down,mg.comp (minD.comp measurable_down),fun x y=>
      ((hinD _ _).trans (hg _ _)).symm⟩
  have rK (j : U) (z : Z) : (K j).r center (R.run z) :=
    before.joint j j.2 (inD z.down)
  let H (i : N) := Chapter1.Common.classOf (K (obsNative i)).r center
  let B (i : N) : Type p := A.carrier i (H i)
  let _ : ∀ i,MeasurableSpace (B i) := fun i=>A.ms i (H i)
  let _ : ∀ i,StandardBorelSpace (B i) := fun i=>A.std i (H i)
  have loc (i : N) : ∃ s : Z→B i,Measurable s ∧
      (∀ x y,G.r x y→s x=s y) ∧ ∀ z,(s z).val∈A.good i (R.run z) :=
    hLocal i R.run ⟨R.b,fun x y=>(R.rel x y).symm⟩ center
      (fun z=>(K (obsNative i)).symm (rK (obsNative i) z))
  choose s ms is vs using loc
  let Cq (i : C) := Quotient.mk (K (obsCompact i)) center
  have hC (i : C) := (Compact i).local_on_class center G hGb.analyticSet R.run R.b
    (fun x y h=>(R.rel x y).2 h) (rK (obsCompact i))
  choose k mk ik vk using hC
  choose e me ie using fun i =>
    measurable_injection_nat_bool_of_countablySeparated (α:=B i)
  choose eC meC ieC using fun i =>
    measurable_injection_nat_bool_of_countablySeparated (α:=( (Compact i).space (Cq i)).carrier)
  let Obs : N⊕C→Z→FairTape := Sum.elim (fun i z=>e i (s i z)) (fun i z=>eC i (k i z))
  have hObs (i : N⊕C) : ∃ s : Z→FairTape,
      Measurable s ∧ (∀ x y,G.r x y→s x=s y) ∧ ∀ z,s z=Obs i z := by
    cases i with
    | inl i => exact ⟨Obs (.inl i),(me i).comp (ms i),fun x y h=>congrArg (e i) (is i x y h),fun _=>rfl⟩
    | inr i => exact ⟨Obs (.inr i),(meC i).comp (mk i),fun x y h=>congrArg (eC i) (ik i x y h),fun _=>rfl⟩
  have ctr (j : P) : ∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ z,
        let E := JointSection (tasks j).S (R.run z)
        let C := {q : (tasks j).Q // q.val.restrict E≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val E)=(⨆ q : C,q.val.val E) := by
    obtain ⟨μ,fμ,hμ⟩ := control j center
    exact ⟨μ,fμ,fun z=>hμ (R.run z) ((K (obsLaw j)).symm (rK (obsLaw j) z))⟩
  obtain ⟨l,ans,pl,ok,pQ,pOpt⟩ := endExact_mixed_native_and_laws_on_one_copy
    (endMenuLiftedFS_prime hcB hb₀ M) R (fun _=>FairTape) (fun i z d=>d=Obs i z) hObs tasks ctr
  let z₀ : Z := Classical.choice ‹Nonempty Z›
  let H := R.run∘l.run∘ULift.up∘outD
  have constant (i : N⊕C) (z : Z) : Obs i (l.run z₀)=Obs i (l.run z) :=
    (ok i z₀).symm.trans (ok i z)
  have hrel (x y : ActualDiagram M) : ActualPrefix M b x y↔F.r (H x) (H y) :=
    (houtD x y).trans ((l.rel (ULift.up (outD x)) (ULift.up (outD y))).symm.trans ((R.rel _ _).symm))
  let copy : JointColorCopy M F K U :=
    ⟨center,H,R.b.comp (l.b.comp (measurable_up.comp moutD)),hrel,
      fun j hj z=>rK ⟨j,hj⟩ (l.run (ULift.up (outD z)))⟩
  refine ⟨copy,fun i=>(s i (l.run z₀)).val,pl,fun i=>k i (l.run z₀),
    ?_,pQ,fun j z=>pOpt j (ULift.up (outD z)),?_,?_⟩
  · intro i z
    have eq := ie i (constant (.inl i) (ULift.up (outD z)))
    change (s i (l.run z₀)).val∈A.good i (R.run (l.run (ULift.up (outD z))))
    exact eq.symm ▸ vs i (l.run (ULift.up (outD z)))
  · intro i z v
    have eq := ieC i (constant (.inr i) (ULift.up (outD z)))
    change _ ≤ (Compact i).g (Cq i) (R.run (l.run (ULift.up (outD z)))) v (k i (l.run z₀))
    exact eq.symm ▸ vk i (l.run (ULift.up (outD z))) v
  · intro i z
    exact endExact_sameMarkedPresentation_of_equal_event (Event i) (mEvent i)
      ((hEvent i _ _ (rK (obsMark i) (l.run (ULift.up (outD z))))).symm)

end
end InvariantsUniversality.Chapter18

#print axioms InvariantsUniversality.Chapter18.jointColor_fix_native_requirements_in_U
