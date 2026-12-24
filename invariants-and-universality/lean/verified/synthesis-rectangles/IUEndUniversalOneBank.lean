import IUEndUniversalPhysicalScores

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.Interval.BankSharpness
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section
universe u v w z f g

structure EndUniversalTestBank {X : Type f} [MeasurableSpace X] {J : Type v}
    {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) where
  K : J→Setoid X
  mK : ∀ i,MeasurableSet {p : X×X | (K i).r p.1 p.2}
  hK : ∀ i x y,E x y→(K i).r x y
  rule : Chapter1.satisfiesKernelRules S T Q (fun i=>(K i).r)
  R : J→X→Set (FairTape×FairTape)
  mR : ∀ i,MeasurableSet {p : X×(FairTape×FairTape) | p.2∈R i p.1}
  same : ∀ i x y,(K i).r x y→R i x=R i y
  attained : ∀ i x,∃ p∈EndExactFairCouplings,p (R i x)=1

def EndUniversalExtremal {a : Ordinal.{u}} {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] (L : LadderSystem.{u})
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (j : J→Ordinal.{u}) : Prop :=
  CutAdmissible (a:=a) L S T Q j ∧
  ∀ U,Chapter1.tail a (Chapter1.cut j U)=ResidualCut a L S T Q U

/-- An admissible vector gives one exact canonical Haar bank. For any
target, the minimal tail forces unit score, and a strict-half score
forces reducibility to this particular vector's tail. -/
theorem endUniversal_actual_bank_sandwich
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hE : Chapter1.Reduces (FS M.L a).rel E ∧ Chapter1.Reduces E (FS M.L a).rel)
    (j : J→Ordinal.{u}) (hj : CutAdmissible (a:=a) M.L S T Q j) :
    ∃ (B : EndUniversalTestBank E S T Q) (e : X→FairTape),MeasurableEmbedding e ∧
      (∀ i x,B.R i x=endMenuHaarEvent (B.K i) e x) ∧
      ∀ (U : Set J) (Z : Type g) [MeasurableSpace Z] [Nonempty Z] (F : Chapter1.Relation Z),
        (Chapter1.Reduces F (IntervalCode M.L (ResidualCut a M.L S T Q U)).rel →
          EndUniversalFixedScores F E U B.R (fun p=>p=1)) ∧
        (EndUniversalFixedScores F E U B.R (fun p=>1/2<p) →
          Chapter1.Reduces F (IntervalCode M.L (Chapter1.tail a (Chapter1.cut j U))).rel) := by
  let := upgradeStandardBorel X
  have hB : Chapter1.intervalAdmissible a S T (allowedLengths M.L a Q) j := by
    rw [← cutAdmissible_eq_bank M S T Q]
    exact hj
  obtain ⟨K₀,hK₀,rule,upper⟩ := borelKernelsForAdmissibleVector M.L a hc ha E S T Q hE.2 j hB
  let K (i : J) : Setoid X := ⟨K₀ i,(hK₀ i).1⟩
  have mK (i : J) : MeasurableSet {p : X×X | (K i).r p.1 p.2} := (hK₀ i).2.2
  obtain ⟨e,he⟩ := endMenuHaar_ambient_code X
  let R (i : J) := endMenuHaarEvent (K i) e
  have same (i : J) (x y : X) (h : (K i).r x y) : R i x=R i y := by
    have eq : {z | (K i).r x z}={z | (K i).r y z} :=
      Set.ext (fun _=>⟨fun hh=>(K i).trans ((K i).symm h) hh,fun hh=>(K i).trans h hh⟩)
    unfold R endMenuHaarEvent
    rw [eq]
  let B : EndUniversalTestBank E S T Q :=
    ⟨K,mK,fun i=>(hK₀ i).2.1,rule,R,fun i=>endMenu_Haar_jointly_Borel (K i) e he (mK i),
      same,fun i x=>⟨endMenuHaarLaw (e x),endMenuHaarLaw_marginals (e x),
        endMenuHaarLaw_optimal (K i) e he (mK i) x x ((K i).refl x)⟩⟩
  refine ⟨B,e,he,fun _ _=>rfl,?_⟩
  intro U Z _ _ F
  constructor
  · intro h
    have hKa : Chapter1.AnalyticCoarsenings E K₀ :=
      ⟨fun i=>(mK i).analyticSet,fun i=>(hK₀ i).1,fun i=>(hK₀ i).2.1⟩
    obtain ⟨x,r⟩ := actual_conditional_lower_of_canonization hc ha M E S T Q
      (actual_analytic_canonization_of_411 hc ha M) hE.1 U K₀ hKa rule
    exact endUniversal_unit_of_joint_class F E U K R same B.attained ⟨x,h.trans r⟩
  · intro h
    obtain ⟨x,r⟩ := endUniversal_joint_class_of_half F E U K R
      (fun i=>endMenuHaarEvent_measurable (K i) e he (mK i))
      (fun i _ _ h=>endMenuHaarEvent_disjoint (K i) e he.injective h) h
    exact r.trans (upper U x)

/-- A single physical bank forces one extremal vector. Necessity only
tests J_{D(U)+1} where D(U)<a, exactly as in the book, and does not
assume the events are XOR events or separators between classes. -/
theorem endUniversal_extremal_of_critical_unit_tests
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (hfwd : Chapter1.Reduces (FS M.L a).rel E) (B : EndUniversalTestBank E S T Q)
    (crit : ∀ U,ResidualCut a M.L S T Q U<a →
      EndUniversalFixedScores (FS M.L (ResidualCut a M.L S T Q U+1)).rel E U B.R (fun p=>p=1) →
      Chapter1.Reduces (FS M.L (ResidualCut a M.L S T Q U+1)).rel
        (IntervalCode M.L (ResidualCut a M.L S T Q U)).rel) :
    ∃ j,EndUniversalExtremal (a:=a) M.L S T Q j := by
  let := upgradeStandardBorel X
  have hKa : Chapter1.AnalyticCoarsenings E (fun i=>(B.K i).r) :=
    ⟨fun i=>(B.mK i).analyticSet,fun i=>(B.K i).iseqv,B.hK⟩
  obtain ⟨j,hj,lower⟩ := endUniversal_one_vec_all_lower_fibers hc ha M E S T Q hfwd
    (fun i=>(B.K i).r) hKa B.rule
  refine ⟨j,hj,fun U=>?_⟩
  let d := ResidualCut a M.L S T Q U
  let l := Chapter1.tail a (Chapter1.cut j U)
  have dl : d≤l := Chapter1.minResidual_le hj a U
  apply dl.antisymm' 
  by_contra h
  have lt : d<l := lt_of_not_ge h
  have la : l≤a := Ordinal.sub_le_self _ _
  have bl : d+1≤l := by simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt lt
  have b₀ : 0<d+1 := by simpa only [Order.succ_eq_add_one] using zero_le.trans_lt (Order.lt_succ d)
  have H (k : Ordinal.{u}) := positiveFS_reduces_interval_iff (d:=k) M.L hc
    (fsStrictBelow_of_countable hc M.L) b₀ (bl.trans la)
  obtain ⟨x,r⟩ := lower U
  have ru := (H l la).2 bl
  have us := endUniversal_unit_of_joint_class (FS M.L (d+1)).rel E U B.K B.R B.same B.attained ⟨x,ru.trans r⟩
  exact (show ¬d+1≤d from not_le_of_gt (by simpa only [Order.succ_eq_add_one] using Order.lt_succ d))
    ((H d (residualCut_le_height M.L S T Q hQ U)).1 (crit U (lt.trans_le la) us))

def EndUniversalBankTests {a : Ordinal.{u}} (L : LadderSystem.{u})
    {X : Type f} [MeasurableSpace X] {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] (E : Chapter1.Relation X)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (B : EndUniversalTestBank E S T Q) : Prop :=
  ∀ (U : Set J) (Z : Type g) [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (F : Setoid Z),MeasurableSet {p : Z×Z | F.r p.1 p.2} →
    let target := Chapter1.Reduces F.r (IntervalCode L (ResidualCut a L S T Q U)).rel
    let one := EndUniversalFixedScores F.r E U B.R (fun p=>p=1)
    let half := EndUniversalFixedScores F.r E U B.R (fun p=>1/2<p)
    (target↔one) ∧ (target↔half)

/-- The exact simultaneous unit and strict-half classification clauses,
together with the converse to extremality, before variable quotas. -/
theorem endUniversal_exact_one_bank_iff
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hQ : ∀ i y,Q i y y)
    (hE : Chapter1.Reduces (FS M.L a).rel E ∧ Chapter1.Reduces E (FS M.L a).rel) :
    (∃ j,EndUniversalExtremal (a:=a) M.L S T Q j) ↔
    ∃ B : EndUniversalTestBank E S T Q, EndUniversalBankTests.{u,v,w,z,f,g} (a:=a) M.L E S T Q B := by
  constructor
  · rintro ⟨j,hj,ext⟩
    obtain ⟨B,_,_,_,hp⟩ := endUniversal_actual_bank_sandwich hc ha M E S T Q hE j hj
    refine ⟨B,?_⟩
    intro U Z _ _ _ F _
    obtain ⟨upper,lower⟩ := hp U Z F.r
    have exactHalf : EndUniversalFixedScores F.r E U B.R (fun p=>1/2<p) →
        Chapter1.Reduces F.r (IntervalCode M.L (ResidualCut a M.L S T Q U)).rel := by
      intro h
      rw [← ext U]
      exact lower h
    have imply := endUniversal_unit_implies_half F.r E U B.R
    exact ⟨⟨upper,exactHalf ∘ imply⟩,⟨imply ∘ upper,exactHalf⟩⟩
  · rintro ⟨B,cert⟩
    apply endUniversal_extremal_of_critical_unit_tests hc ha M E S T Q hQ hE.1 B
    intro U _ witness
    let b := ResidualCut a M.L S T Q U+1
    let V := (FS M.L b).carrier
    let Z := ULift.{g} V
    let _ : StandardBorelSpace V := fsStandard M.L b
    let := upgradeStandardBorel V
    let _ : PolishSpace Z := (Homeomorph.ulift : Z ≃ₜ V).isClosedEmbedding.polishSpace
    let _ : BorelSpace Z := inferInstanceAs (BorelSpace (ULift.{g} V))
    let _ : Nonempty Z := ⟨ULift.up (FS M.L b).point⟩
    let F : Setoid Z := ⟨fun x y=>(FS M.L b).rel x.down y.down,⟨fun _=>(FS M.L b).equiv.refl _,
      fun h=>(FS M.L b).equiv.symm h,fun h k=>(FS M.L b).equiv.trans h k⟩⟩
    have mF : MeasurableSet {p : Z×Z | F.r p.1 p.2} :=
      ((measurable_down.comp measurable_fst).prodMk (measurable_down.comp measurable_snd)) (fsBorel M.L b)
    obtain ⟨r,mr,rr,wR⟩ := witness
    have w : EndUniversalFixedScores F.r E U B.R (fun p=>p=1) := by
      refine ⟨r∘ULift.down,mr.comp measurable_down,fun x y=>rr x.down y.down,?_⟩
      intro i hi
      obtain ⟨q,hq,h⟩ := wR i hi
      exact ⟨q,hq,fun z=>h z.down⟩
    obtain ⟨g,mg,hg⟩ := (cert U Z F mF).1.mpr w
    exact ⟨g∘ULift.up,mg.comp measurable_up,fun x y=>hg (ULift.up x) (ULift.up y)⟩

#print axioms endUniversal_exact_one_bank_iff

#print axioms endUniversal_actual_bank_sandwich
#print axioms endUniversal_extremal_of_critical_unit_tests

end
end InvariantsUniversality.Chapter18
