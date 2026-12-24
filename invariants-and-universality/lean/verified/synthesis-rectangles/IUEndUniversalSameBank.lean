import IUEndUniversalOneBank
import IUEndUniversalExplicitPrefixBank

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u v w z f g m

/-- These are the literal prefix kernels and XOR sections obtained from
the one supplied Borel reduction and the one ambient label injection. -/
def endUniversal_explicitHaarBank
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (p : X→(FS M.L a).carrier) (mp : Measurable p) (ep : ∀ x y,E x y↔(FS M.L a).rel (p x) (p y))
    (j : J→Ordinal.{u}) (hj : CutAdmissible (a:=a) M.L S T Q j)
    (e : X→FairTape) (he : MeasurableEmbedding e) :
    EndUniversalTestBank E S T Q := by
  let K (i : J) := endUniversal_prefixKernel M.L p (j i)
  have mK (i : J) := endUniversal_prefixKernel_borel M.L hc p mp (j i)
  have kr := endUniversal_prefixKernel_rules M.L hc ha E S T Q p mp ep j hj
  let R (i : J) := endMenuHaarEvent (K i) e
  refine ⟨K,mK,kr.1,kr.2.1,R,fun i=>endMenu_Haar_jointly_Borel (K i) e he (mK i),?_,?_⟩
  · intro i x y h
    have eq : {z | (K i).r x z}={z | (K i).r y z} :=
      Set.ext (fun _=>⟨fun hh=>(K i).trans ((K i).symm h) hh,fun hh=>(K i).trans h hh⟩)
    unfold R endMenuHaarEvent
    rw [eq]
  · intro i x
    exact ⟨endMenuHaarLaw (e x),endMenuHaarLaw_marginals (e x),
      endMenuHaarLaw_optimal (K i) e he (mK i) x x ((K i).refl x)⟩

theorem endUniversal_explicitHaarBank_tests
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hFwd : Chapter1.Reduces (FS M.L a).rel E)
    (p : X→(FS M.L a).carrier) (mp : Measurable p) (ep : ∀ x y,E x y↔(FS M.L a).rel (p x) (p y))
    (j : J→Ordinal.{u}) (hj : EndUniversalExtremal (a:=a) M.L S T Q j)
    (e : X→FairTape) (he : MeasurableEmbedding e) :
    EndUniversalBankTests.{u,v,w,z,f,g} (a:=a) M.L E S T Q
      (endUniversal_explicitHaarBank hc ha M E S T Q p mp ep j hj.1 e he) := by
  let B := endUniversal_explicitHaarBank hc ha M E S T Q p mp ep j hj.1 e he
  let := upgradeStandardBorel X
  have hK : Chapter1.AnalyticCoarsenings E (fun i=>(B.K i).r) :=
    ⟨fun i=>(B.mK i).analyticSet,fun i=>(B.K i).iseqv,B.hK⟩
  have kr := endUniversal_prefixKernel_rules M.L hc ha E S T Q p mp ep j hj.1
  intro U Z _ _ _ F _
  have upper (h : EndUniversalFixedScores F.r E U B.R (fun p=>1/2<p)) :
      Chapter1.Reduces F.r (IntervalCode M.L (ResidualCut a M.L S T Q U)).rel := by
    obtain ⟨x,r⟩ := endUniversal_joint_class_of_half F.r E U B.K B.R
      (fun i=>endMenuHaarEvent_measurable (B.K i) e he (B.mK i))
      (fun i _ _ hr=>endMenuHaarEvent_disjoint (B.K i) e he.injective hr) h
    rw [← hj.2 U]
    exact r.trans (kr.2.2 U x)
  have lower (h : Chapter1.Reduces F.r (IntervalCode M.L (ResidualCut a M.L S T Q U)).rel) :
      EndUniversalFixedScores F.r E U B.R (fun p=>p=1) := by
    obtain ⟨x,red⟩ := actual_conditional_lower_of_canonization hc ha M E S T Q
      (actual_analytic_canonization_of_411 hc ha M) hFwd U (fun i=>(B.K i).r) hK B.rule
    exact endUniversal_unit_of_joint_class F.r E U B.K B.R B.same B.attained ⟨x,h.trans red⟩
  have uh := endUniversal_unit_implies_half F.r E U B.R
  exact ⟨⟨lower,upper ∘ uh⟩,⟨uh ∘ lower,upper⟩⟩

/-- The full menu alternative holds for this same bank restricted to U,
not for a new bank realizing the same ordinal upper bound. -/
theorem endUniversal_existingHaarBank_failed_jump
    {b : Ordinal.{u}} (hb : 0<b) (hcB : Countable (Iio b))
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    (E : Setoid X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (B : EndUniversalTestBank E.r S T Q) (e : X→FairTape) (he : MeasurableEmbedding e)
    (hR : ∀ i x,B.R i x=endMenuHaarEvent (B.K i) e x)
    (U : Set J)
    (fail : ¬EndUniversalFixedScores (FS (instantiatedPrintedIntervalTheorem b hcB).L b).rel
      E.r U B.R (fun p=>0<p))
    (φ : endMenuActualDiagram hcB→X) (mφ : Measurable φ)
    (hφ : ∀ x y,Prefix (printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule) b x y ↔
      E.r (φ x) (φ y)) :
    EndMenuFixedCopyTail.{u,v,f,m} hcB E (fun i : U=>B.R i.val) φ := by
  let := upgradeStandardBorel X
  let N := instantiatedPrintedIntervalTheorem b hcB
  let hK (i : U) := B.K i.val
  have hNo : ¬∃ Ψ : endMenuActualDiagram hcB→X, Measurable Ψ ∧
      (∀ x y,Prefix (printedDiagramSpec N.schedule) b x y ↔ E.r (Ψ x) (Ψ y)) ∧
      ∀ i : U,∀ x y,(hK i).r (Ψ x) (Ψ y) := by
    rintro ⟨Ψ,mΨ,hΨ,oneClass⟩
    let r : Chapter1.Reduces (FS N.L b).rel (ActualPrefix N b) := (N.initial b hb le_rfl).1
    let pt : endMenuActualDiagram hcB := fun k n=>distinctEntry _ n
    have joint : ∃ x,Chapter1.Reduces (FS N.L b).rel
        (Chapter1.restrictRel E.r (Chapter1.pointClass (Chapter1.joint (fun i=>(B.K i).r) U) x)) := by
      refine ⟨Ψ pt,?_⟩
      obtain ⟨q,mq,hq⟩ := r
      refine ⟨fun x=>⟨Ψ (q x),fun i hi=>oneClass ⟨i,hi⟩ pt (q x)⟩,
        (mΨ.comp mq).subtype_mk,fun x y=>(hq x y).trans (hΨ _ _)⟩
    have unit := endUniversal_unit_of_joint_class (FS N.L b).rel E.r U B.K B.R B.same B.attained joint
    apply fail
    obtain ⟨q,mq,rq,score⟩ := unit
    refine ⟨q,mq,rq,?_⟩
    intro i hi
    obtain ⟨μ,hμ,h⟩ := score i hi
    exact ⟨μ,hμ,fun x=>(h x).symm ▸ zero_lt_one⟩
  exact endMenu_failure_every_copy hcB hb E hK
    (fun i=>(B.mK i.val).analyticSet) (fun i=>B.hK i.val) φ mφ hφ hNo (fun i=>B.R i.val)
    (fun i x=>hR i.val x ▸ endMenuHaarEvent_measurable (hK i) e he (B.mK i.val) x)
    (fun i x y h=>by
      rw [hR,hR]
      exact endMenuHaarEvent_disjoint (hK i) e he.injective h)

#print axioms endUniversal_explicitHaarBank
#print axioms endUniversal_explicitHaarBank_tests
#print axioms endUniversal_existingHaarBank_failed_jump
end
end InvariantsUniversality.Chapter18
