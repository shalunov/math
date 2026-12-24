import IUEndExactNativeSpine
import IUEndExactHaarRestricted

open Set Function Ordinal Order MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u v w z f k

/-- Actual fixed row and column images in one standard Borel host.
The physical comparison must reproduce every table entry pointwise. -/
structure EndExactFixedMarkReadout (A : Set FairTape) where
  host : Type k
  ms : MeasurableSpace host
  std : letI := ms; StandardBorelSpace host
  comparison : Set (host×host)
  measurable_comparison : letI := ms; MeasurableSet comparison
  image : Bool→FairTape→host
  measurable_image : letI := ms; ∀ i,Measurable (image i)
  exact_comparison : ∀ p : FairTape×FairTape,
    xorDifference p∈A ↔ (image false p.1,image true p.2)∈comparison

/-- Separate the ordinal proof, which uses the literal error over all Haar
couplings, from the physical proof that an actual fixed marked Boolean
power supplies the fixed host and its exact row/column comparisons. -/
theorem endExact_marksOnly_of_nativeFixedReadout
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
      ∀ (A : J→X→Set FairTape),
        (∀ j,MeasurableSet {p : X×FairTape | p.2∈A j p.1}) →
        (∀ j x y,(K j).r x y→A j x=A j y) →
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
  · intro hcut K hKa hK hRules A mA hA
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
      rw [← hA j center (g x) (hClass j x),E.exact_comparison]
      simp
    rw [eq,measure_empty]
    exact ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top
  · intro H
    by_contra hfail
    let := upgradeStandardBorel X
    obtain ⟨K,e,he,mK,hK,hRule,hAll⟩ := endExact_ordinal_countertests.{u,v,w,z,f,k} hc hb₀ hb S T Q hQ F hE hfail
    let A j x := e '' {y | (K j).r x y}
    have hConst (j : J) (x y : X) (h : (K j).r x y) : A j x=A j y := by
      show e '' {s | (K j).r x s} = e '' {s | (K j).r y s}
      apply congrArg (fun s : Set X => e '' s)
      ext s
      exact ⟨fun hx=>(K j).trans ((K j).symm h) hx,fun hy=>(K j).trans h hy⟩
    obtain ⟨g,mg,hg,h⟩ := H K (fun j=>(mK j).analyticSet) hK hRule A
      (fun j=>endExact_class_labels_jointly_Borel (K j) e he (mK j)) hConst
    choose W mW std R lab mR ml iL hL using h
    let _ : ∀ j,MeasurableSpace (W j) := mW
    let _ : ∀ j,StandardBorelSpace (W j) := std
    exact (hAll g mg hg).2.2 W R mR ⟨lab,ml,iL,hL⟩

#print axioms endExact_marksOnly_of_nativeFixedReadout
end
end InvariantsUniversality.Chapter18
