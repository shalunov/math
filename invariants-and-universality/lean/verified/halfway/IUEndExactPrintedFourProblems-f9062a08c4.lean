import IUEndExactRestrictedMultiplicity
import IUPrintedMarkedEventFixedRolesAndIdentityExact

open Set Function Ordinal Order MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.MarkedTable
noncomputable section
universe u v w z f k k₀ k₁ k₂ m x p q t

/-- The fixed physical comparator is the literal term inequality of
two tuples of finite Boolean-power partitions, not an assumed decoder. -/
def endExact_nativeMarkedReadout
    (A : Set FairTape) (mA : MeasurableSet A)
    {K : Type k} [Countable K] (e : ℕ→K) (he : Surjective e)
    {I : Type k₁} {J : Type k₂} [Fintype I] [Fintype J]
    (a b : I→K) (c d : J→K) (t : (I→K)→(J→K)→K)
    (h₀ : t a c=t a d) (h₁ : t b c≠t b d) :
    EndExactFixedMarkReadout.{max k k₁ k₂} A := by
  let F : Unit→Set FairTape := fun _=>A
  have mF : MeasurableSet {p : Unit×FairTape | p.2∈F p.1} := measurable_snd mA
  let W := FixedRoleHost F mF e (I:=I) (J:=J) ()
  exact ⟨W,inferInstance,standardBorel_fixedRoleHost F mF e (),
    fixedRoleComparisonSet F mF e he c t (),measurableSet_fixedRoleComparisonSet F mF e he c t (),
    fixedRoleImage F mF e he a b c d (),measurable_fixedRoleImage F mF e he a b c d (),
    fixedRoleImage_exact_comparison F mF e he a b c d t h₀ h₁ ()⟩

abbrev EndExactS3 := Equiv.Perm (Fin 3)

private def endExactSwap01 : EndExactS3 := Equiv.swap 0 1
private def endExactSwap12 : EndExactS3 := Equiv.swap 1 2
private def endExactComm (a b : EndExactS3) : EndExactS3 := a*b*a⁻¹*b⁻¹

private theorem endExactComm_nonidentity :
    endExactComm endExactSwap01 1 ≠ endExactComm endExactSwap01 endExactSwap12 := by
  intro h
  have hh := Equiv.congr_fun h (0 : Fin 3)
  change (0 : Fin 3) = 2 at hh
  exact (by decide : (0 : Fin 3) ≠ 2) hh

/-- A concrete countable-group instance, using the true noncommuting
transpositions in the finite group S3. No term-witness premise remains. -/
def endExact_S3_markedReadout (A : Set FairTape) (mA : MeasurableSet A) :
    EndExactFixedMarkReadout.{0} A := by
  let e := (exists_surjective_nat EndExactS3).choose
  exact endExact_nativeMarkedReadout A mA e (exists_surjective_nat EndExactS3).choose_spec
    (fun _ : Unit=>1) (fun _=>endExactSwap01) (fun _ : Unit=>1) (fun _=>endExactSwap12)
    (fun p q=>endExactComm (p ()) (q ()))
    (by simp [endExactComm]) endExactComm_nonidentity

/-- The printed robust marked-only restriction with any countable number
of tests at each observed index, physical Haar couplings, arbitrary
standard Borel hosts, and the exact strict threshold. -/
theorem endExact_marked_all_countable_iff
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r ∧
      Chapter1.Reduces F.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    (∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a) ↔
    ∀ (K : J→Setoid X), (∀ j,AnalyticBorelGraph (K j).r) →
      (∀ j x y,F.r x y→(K j).r x y) → Chapter1.satisfiesKernelRules S T Q (fun j=>(K j).r) →
      ∀ (N : Type v) [Countable N] (obs : N→J) (A : N→X→Set FairTape),
        (∀ j,MeasurableSet {p : X×FairTape | p.2∈A j p.1}) →
        (∀ j x y,(K (obs j)).r x y→A j x=A j y) →
        ∃ g : Diagram D→X,Measurable g ∧ (∀ x y,Prefix D b x y ↔ F.r (g x) (g y)) ∧
          ∀ j,∃ (W : Type) (mW : MeasurableSpace W), letI := mW
            StandardBorelSpace W ∧
            ∃ (R : Set (W×W)) (lab : Bool→Diagram D×FairTape→W),
              MeasurableSet R ∧ (∀ d,Measurable (lab d)) ∧
              (∀ d x y,F.r (g x) (g y)→∀ᵐ t ∂fair ℕ,lab d (x,t)=lab d (y,t)) ∧
              ∀ x (q : Measure (FairTape×FairTape)),q.fst=fair ℕ → q.snd=fair ℕ →
                q (endExact_mark_error (fun z=>A j (g z)) R lab x)<1/2 :=
  endExact_marks_all_countable_of_native endExact_S3_markedReadout hc hb₀ hb S T Q hQ F hE

/-- One literal presentation, with the Borel identity map on the finite
partition records, preserves every native finitary operation and
each of the original marked fiber values. -/
def EndExactSameMarkedPresentation
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    (A : X→Set FairTape) (mA : MeasurableSet {p : X×FairTape | p.2∈A p.1})
    (x y : X) : Prop :=
  ∀ (K : Type k) [Countable K] (e : ℕ→K) (he : Surjective e),
    ∃ E : EventPartitionFiber A mA e x ≃ᵐ EventPartitionFiber A mA e y,
      (∀ p,(E p).val=p.val) ∧
      (∀ (I : Type k₀) [Fintype I] (op : (I→K)→K) (p : I→EventPartitionFiber A mA e x),
        E (partitionOperation (eventCodeOps A mA) (eventCodeSemantics A mA) e he op x p) =
          partitionOperation (eventCodeOps A mA) (eventCodeSemantics A mA) e he op y (fun i=>E (p i))) ∧
      ∀ (a b : K) (mask : CantorMask),E (eventMask A mA e he a b x mask)=eventMask A mA e he a b y mask

theorem endExact_sameMarkedPresentation_of_equal_event
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    (A : X→Set FairTape) (mA : MeasurableSet {p : X×FairTape | p.2∈A p.1})
    {x y : X} (eq : A x=A y) : EndExactSameMarkedPresentation.{f,k,k₀} A mA x y := by
  intro K _ e he
  let E := eventFiber_reindexIdentity A mA eq e
  refine ⟨E,fun _=>rfl,?_,?_⟩
  · intro I _ op p
    apply Subtype.ext
    exact eventPartitionOperation_values_eq A mA eq e op (fun i=>(p i).val)
  · intro a b mask
    apply Subtype.ext
    rfl

set_option maxHeartbeats 1600000 in
theorem endExact_printed_passing_all_four
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hfwd : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r)
    (hcut : ∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a)
    (K : J→Setoid X)
    (hKa : ∀ j,AnalyticBorelGraph (K j).r)
    (hKc : ∀ j x y,F.r x y → (K j).r x y)
    (hRule : Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r))
    {N : Type x} [Countable N] (obsNative : N→J)
    (A : Chapter1.Common.Problem.{x,f,f,p}
      (fun _ : N=>X) (fun i=>(K (obsNative i)).r) (fun _=>id))
    (hLocal : A.Local F.r (endMenuLiftedFS.{u,f}
      (instantiatedPrintedIntervalTheorem b (countableOrdinalDown hc hb)).L b).r)
    {P : Type m} [Countable P] (obsLaw : P→J)
    (tasks : P→LocalExperiment X F)
    (control : ∀ j y,∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ x,(K (obsLaw j)).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val R)=(⨆ q : C,q.val.val R))
    {C : Type t} [Countable C] (obsCompact : C→J)
    (Compact : let := upgradeStandardBorel X
      ∀ i : C,EndExactCompactField.{f,p,q} F (K (obsCompact i)))
    {Marks : Type*} (obsMark : Marks→J)
    (Event : Marks→X→Set FairTape)
    (_mEvent : ∀ i,MeasurableSet {p : X×FairTape | p.2∈Event i p.1})
    (hEvent : ∀ i x y,(K (obsMark i)).r x y → Event i x=Event i y) :
    let := upgradeStandardBorel X
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ (center : X) (g : Diagram D→X) (answer : ∀ i,A.Answer i)
      (p : ∀ j,Measure (tasks j).Space)
      (d : ∀ i,(Compact i).space (Quotient.mk (K (obsCompact i)) center) |>.carrier),
      Measurable g ∧ (∀ x y,Prefix D b x y ↔ F.r (g x) (g y)) ∧
      (∀ j z,(K j).r center (g z)) ∧
      (∀ i z,answer i∈A.good i (g z)) ∧ (∀ j,p j∈(tasks j).Q) ∧
      (∀ j z,p j (JointSection (tasks j).S (g z))=⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S (g z))) ∧
      (∀ i z v,
        (Compact i).c (Quotient.mk _ center) (g z) v ≤ (Compact i).g (Quotient.mk _ center) (g z) v (d i)) ∧
      ∀ i z,EndExactSameMarkedPresentation.{f,k,k₀} (Event i) (_mEvent i) (g z) center := by
  let := upgradeStandardBorel X
  obtain ⟨center,g,answer,p,d,mg,rel,cls,native,pok,opt,quotas,ev⟩ :=
    endExact_passing_cut_all_native_requirements hc hb₀ hb S T Q hQ F hfwd hcut K hKa hKc hRule
      obsNative A hLocal obsLaw tasks control obsCompact Compact obsMark Event _mEvent hEvent
  exact ⟨center,g,answer,p,d,mg,rel,cls,native,pok,opt,quotas,
    fun i z=>endExact_sameMarkedPresentation_of_equal_event (Event i) (_mEvent i) (ev i z)⟩

#print axioms endExact_printed_passing_all_four

#print axioms endExact_S3_markedReadout
#print axioms endExact_marked_all_countable_iff
#print axioms endExact_sameMarkedPresentation_of_equal_event

end
end InvariantsUniversality.Chapter18
