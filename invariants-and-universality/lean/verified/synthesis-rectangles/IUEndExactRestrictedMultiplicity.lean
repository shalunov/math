import IUEndExactHaarRestricted
import IUEndExactAffineRestricted
import IUEndExactMarkedRestrictedCore

open Set Function Ordinal Order MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section
universe u v w z f k

theorem endExact_Haar_all_countable_iff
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
        (∀ j x,(A j x).Nonempty) → (∀ j x y,(K (obs j)).r x y→A j x=A j y) →
        ∃ (r : Diagram D→X) (q : N→Measure (FairTape×FairTape)),Measurable r ∧
          (∀ x y,Prefix D b x y ↔ F.r (r x) (r y)) ∧
          (∀ j,(q j).fst=fair ℕ ∧ (q j).snd=fair ℕ) ∧
          ∀ j z,0<q j (xorDifference ⁻¹' A j (r z)) := by
  classical
  let hcB := countableOrdinalDown hc hb
  let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
  constructor
  · intro hcut K hKa hKc hRule N _ obs A mA neA heA
    obtain ⟨center,g,mg,hg,hC⟩ := endExact_passing_cut_joint_copy hc hb₀ hb S T Q hQ F hE.1 hcut K hKa hKc hRule
    choose t ht using fun j=>neA j center
    refine ⟨g,fun j=>endMenuHaarLaw (t j),mg,hg,fun j=>endMenuHaarLaw_marginals (t j),?_⟩
    intro j z
    have mz : MeasurableSet (A j (g z)) := (measurable_const.prodMk measurable_id) (mA j)
    rw [endExactHaar_success_of_member mz (t j) ((heA j center (g z) (hC (obs j) z)) ▸ ht j)]
    exact zero_lt_one
  · intro H
    exact (endExact_Haar_only_iff hc hb₀ hb S T Q hQ F hE).mpr
      (fun K hKa hK hRule=>H K hKa hK hRule J id)


theorem endExact_affine_all_countable_iff
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r ∧
      Chapter1.Reduces F.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel) :
    let := upgradeStandardBorel X
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    (∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a) ↔
    ∀ (K : J→Setoid X), (∀ j,AnalyticBorelGraph (K j).r) →
      (∀ j x y,F.r x y→(K j).r x y) → Chapter1.satisfiesKernelRules S T Q (fun j=>(K j).r) →
      ∀ (N : Type v) [Countable N] (obs : N→J)
        (m d c : N→X→Bool→ℝ), (∀ j,endExact_affineClassTests F (K (obs j)) (m j) (d j) (c j)) →
      ∃ (g : Diagram D→X) (p : N→unitInterval),Measurable g ∧
        (∀ x y,Prefix D b x y ↔ F.r (g x) (g y)) ∧
        ∀ j x i,c j (g x) i≤endExact_affineTestReading (m j (g x) i) (d j (g x) i) (p j) := by
  let := upgradeStandardBorel X
  let hcB := countableOrdinalDown hc hb
  let M := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec M.schedule
  constructor
  · intro hcut K hKa hK hRules N _ obs m d c h
    let G := endMenuLiftedFS.{u,f} M.L b
    let Z := ULift.{f} (FS M.L b).carrier
    let _ : Nonempty Z := ⟨ULift.up (FS M.L b).point⟩
    let _ : StandardBorelSpace (FS M.L b).carrier := fsStandard M.L b
    let := upgradeStandardBorel (FS M.L b).carrier
    let _ : PolishSpace Z := (Homeomorph.ulift : Z ≃ₜ (FS M.L b).carrier).isClosedEmbedding.polishSpace
    let _ : BorelSpace Z := inferInstanceAs (BorelSpace (ULift.{f} (FS M.L b).carrier))
    have hGb : MeasurableSet {p : Z×Z | G.r p.1 p.2} :=
      ((measurable_down.comp measurable_fst).prodMk (measurable_down.comp measurable_snd)) (fsBorel M.L b)
    obtain ⟨center,g,mg,hg,hClass⟩ :=
      endExact_passing_cut_joint_copy hc hb₀ hb S T Q hQ F hE.1 hcut K hKa hK hRules
    obtain ⟨inD,minD,hinD⟩ := (M.initial b hb₀ le_rfl).1
    obtain ⟨outD,moutD,houtD⟩ := (M.initial b hb₀ le_rfl).2
    let R : BorelRelCopy G F :=
      ⟨g∘inD∘ULift.down,mg.comp (minD.comp measurable_down),fun x y=>
        ((hinD _ _).trans (hg _ _)).symm⟩
    have rK (j : J) (z : Z) : (K j).r center (R.run z) := hClass j (inD z.down)
    let Valid (j : N) (z : Z) (p : unitInterval) := ∀ i,c j (R.run z) i≤
      endExact_affineTestReading (m j (R.run z) i) (d j (R.run z) i) p
    have loc (j : N) : ∃ k : Z→unitInterval,Measurable k ∧
        (∀ x y,G.r x y→k x=k y) ∧ ∀ z,Valid j z (k z) :=
      endExact_compact_quotas_local_on_joint_copy F (K (obs j)) center G hGb.analyticSet R.run R.b
        (fun x y h'=>(R.rel x y).2 h') (rK (obs j))
        (fun x i=>endExact_affineTestReading (m j x i) (d j x i)) (c j)
        (fun _ _=>(endExact_affineTestReading_continuous _ _).upperSemicontinuous)
        ((h j).1 center) (fun x _=>endExact_affineTest_mix F (K (obs j)) center x (m j) (d j)) ((h j).2 center)
    obtain ⟨l,p,ok⟩ := endExact_mixed_native_simultaneous G (endMenuLiftedFS_prime hcB hb₀ M)
      (fun _ : N=>unitInterval) Valid loc
    let H := R.run∘l.run∘ULift.up∘outD
    refine ⟨H,p,R.b.comp (l.b.comp (measurable_up.comp moutD)),?_,fun j z=>ok j (ULift.up (outD z))⟩
    intro x y
    exact (houtD x y).trans ((l.rel (ULift.up (outD x)) (ULift.up (outD y))).symm.trans ((R.rel _ _).symm))
  · intro H
    exact (endExact_affineOnly_iff hc hb₀ hb S T Q hQ F hE).mpr
      (fun K hKa hK hRule=>H K hKa hK hRule J id)


theorem endExact_marks_all_countable_of_native
    (native : ∀ A : Set FairTape,MeasurableSet A→EndExactFixedMarkReadout.{k} A)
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
          ∀ j,∃ (W : Type k) (mW : MeasurableSpace W), letI := mW
            StandardBorelSpace W ∧
            ∃ (R : Set (W×W)) (lab : Bool→Diagram D×FairTape→W),
              MeasurableSet R ∧ (∀ d,Measurable (lab d)) ∧
              (∀ d x y,F.r (g x) (g y)→∀ᵐ t ∂fair ℕ,lab d (x,t)=lab d (y,t)) ∧
              ∀ x (q : Measure (FairTape×FairTape)),q.fst=fair ℕ → q.snd=fair ℕ →
                q (endExact_mark_error (fun z=>A j (g z)) R lab x)<1/2 := by
  classical
  let hcB := countableOrdinalDown hc hb
  let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
  constructor
  · intro hcut K hKa hK hRules N _ obs A mA hA
    obtain ⟨center,g,mg,hg,hClass⟩ :=
      endExact_passing_cut_joint_copy hc hb₀ hb S T Q hQ F hE.1 hcut K hKa hK hRules
    refine ⟨g,mg,hg,fun j=>?_⟩
    let E := native (A j center) ((measurable_const.prodMk measurable_id) (mA j))
    let _ : MeasurableSpace E.host := E.ms
    let R := E.comparison
    let lab (d : Bool) (p : Diagram D×FairTape) := E.image d p.2
    refine ⟨E.host,E.ms,E.std,R,lab,E.measurable_comparison,
      fun d=>(E.measurable_image d).comp measurable_snd,fun _ _ _ _=>Filter.Eventually.of_forall (fun _=>rfl),
      ?_⟩
    intro x q _ _
    have eq : endExact_mark_error (fun z=>A j (g z)) R lab x=∅ := by
      ext p
      rw [Set.mem_empty_iff_false]
      change (¬(xorDifference p∈A j (g x) ↔ (E.image false p.1,E.image true p.2)∈E.comparison)) ↔ False
      rw [← hA j center (g x) (hClass (obs j) x),E.exact_comparison]
      simp
    rw [eq,measure_empty]
    exact ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top
  · intro H
    exact (endExact_marksOnly_of_nativeFixedReadout native hc hb₀ hb S T Q hQ F hE).mpr
      (fun K hKa hK hRule=>H K hKa hK hRule J id)

#print axioms endExact_marks_all_countable_of_native
#print axioms endExact_Haar_all_countable_iff
#print axioms endExact_affine_all_countable_iff
end
end InvariantsUniversality.Chapter18
