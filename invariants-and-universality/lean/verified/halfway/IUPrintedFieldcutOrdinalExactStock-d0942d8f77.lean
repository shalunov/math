import IUEndExactPrintedFourProblems

open Set Function Ordinal Order MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer

noncomputable section
universe u f v k

/-- The arbitrary jointly Borel field from 16.2.9, with the actual
Borel homomorphism into the analytic target as part of the data. -/
structure FieldcutEventFamily {X : Type f} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (E : Setoid X) (H : Setoid Y) where
  obs : X→Y
  measurable_obs : Measurable obs
  carries_obs : ∀ x y,E.r x y→H.r (obs x) (obs y)
  event : X→Set FairTape
  joint_event : MeasurableSet {p : X×FairTape | p.2∈event p.1}
  class_event : ∀ x y,H.r (obs x) (obs y)→event x=event y

/-- The literal strict supremum threshold over all physical Haar
couplings, for each parameter separately. -/
def FieldcutMarkGood {Z : Type u} [MeasurableSpace Z] {X : Type f}
    (E : Setoid X) (A : X→Set FairTape) (g : Z→X) : Prop :=
  ∃ (W : Type k) (mW : MeasurableSpace W), letI := mW
    StandardBorelSpace W ∧
    ∃ (R : Set (W×W)) (lab : Bool→Z×FairTape→W),
      MeasurableSet R ∧ (∀ d,Measurable (lab d)) ∧
      (∀ d x y,E.r (g x) (g y)→∀ᵐ t ∂fair ℕ,lab d (x,t)=lab d (y,t)) ∧
      ∀ x,(⨆ q : {q : Measure (FairTape×FairTape) // q.fst=fair ℕ ∧ q.snd=fair ℕ},
        q.val (endExact_mark_error (fun z=>A (g z)) R lab x))<1/2

section Ordinal
variable {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
variable {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
  {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
variable (E : Setoid X) (H : Setoid Y)
variable (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel E.r ∧
    Chapter1.Reduces E.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel)

include hb₀ hE in
set_option maxHeartbeats 1500000 in
theorem fieldcut_constant_event_copy (hH : AnalyticBorelGraph H.r)
    (hTest : ¬ Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L (badCutThreshold a b)).rel H.r)
    (F : FieldcutEventFamily E H) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ (center : X) (g : Diagram D→X),Measurable g ∧
      (∀ x y,Prefix D b x y ↔ E.r (g x) (g y)) ∧ ∀ x,F.event (g x)=F.event center := by
  let hcB := countableOrdinalDown hc hb
  let M := instantiatedPrintedIntervalTheorem a hc
  let N := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec N.schedule
  let ha := hb₀.trans_le hb
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  obtain ⟨q,_,_⟩ := hE.1
  let _ : Nonempty X := ⟨q (FS M.L a).point⟩
  let _ : Nonempty Y := ⟨F.obs (q (FS M.L a).point)⟩
  have str : FSStrictBelow (a:=a) M.L := by
    intro s t _ hst ht
    exact InvariantsUniversality.Chapter4.VirtualBaire.fs_strict_of_lt M.L (countableOrdinalDown hc ht) hst
  have all := (positive_forced_target_iff_of_canonization_and_strictness hc ha M E.r H.r H.iseqv
    hH (actual_analytic_canonization_of_411 hc ha M) str hE.1 hE.2 b hb₀ hb).2 hTest
  obtain ⟨center,g,mg,hg⟩ := all F.obs ⟨F.measurable_obs,F.carries_obs⟩
  obtain ⟨outD,mout,hout⟩ := (N.initial b hb₀ le_rfl).2
  obtain ⟨r,mr,hr⟩ := fsChangeLadders N.L M.L b hcB
  refine ⟨center,fun x=>(g (r (outD x))).val,measurable_subtype_coe.comp (mg.comp (mr.comp mout)),?_,?_⟩
  · intro x y
    exact (hout x y).trans ((hr _ _).trans (hg _ _))
  · intro x
    exact F.class_event _ _ (H.symm (show H.r (F.obs center) (F.obs (g (r (outD x))).val) from
      (g (r (outD x))).property))

omit [StandardBorelSpace Y] in
include hb₀ hE in
set_option maxHeartbeats 1500000 in
theorem fieldcut_sharp_event_no_mark_copy
    (hTest : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L (badCutThreshold a b)).rel H.r) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ F : FieldcutEventFamily E H,
      ¬∃ g : Diagram D→X,Measurable g ∧
        (∀ x y,Prefix D b x y ↔ E.r (g x) (g y)) ∧ FieldcutMarkGood.{u+1,f,k} E F.event g := by
  let hcB := countableOrdinalDown hc hb
  let M := instantiatedPrintedIntervalTheorem a hc
  let N := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec N.schedule
  let j : Unit→Ordinal.{u} := fun _=>badCutThreshold a b
  have ht := badCutThreshold_mem (a:=a) hb₀
  have hpos := badCutThreshold_pos (a:=a) hb₀ hb
  let C : Unit→Chapter1.Relation Y := fun _=>H.r
  have ha : CutAdmissible (a:=a) M.L oneBefore oneAfter C j := by
    refine ⟨fun _=>ht.1,fun _=>?_⟩
    change Chapter1.Reduces (IntervalCode M.L (Chapter1.tail (Chapter1.cut j univ) (Chapter1.cut j ∅))).rel H.r
    rw [singletonCut,Chapter1.cut_empty,Chapter1.tail,Ordinal.sub_zero]
    rw [show j ()=badCutThreshold a b from rfl,IntervalCode,ite_eq_right hpos.ne']
    exact hTest
  have hf : ¬∀ j',CutAdmissible (a:=a) M.L oneBefore oneAfter C j'→Chapter1.cut j' univ+b≤a := by
    intro h
    have bad := h j ha
    rw [singletonCut] at bad
    exact ht.2.not_ge bad
  let := upgradeStandardBorel X
  obtain ⟨i,_,_⟩ := hE.1
  let _ : Nonempty X := ⟨i (FS M.L a).point⟩
  obtain ⟨h,_,_⟩ := hTest
  let _ : Nonempty Y := ⟨h (FS M.L (badCutThreshold a b)).point⟩
  obtain ⟨K,e,he,mK,hK,hRule,hBad⟩ :=
    endExact_ordinal_countertests hc hb₀ hb oneBefore oneAfter C (fun _=>H.refl) E hE hf
  obtain ⟨f,mf,hKer⟩ := global_of_oneRule H.r (fun i=>(K i).r) hRule
  let A (x : X) := e '' {y | (K ()).r x y}
  let F : FieldcutEventFamily E H := ⟨f,mf,fun x y hE'=>(hKer x y).1 (hK () x y hE'),
    A,endExact_class_labels_jointly_Borel (K ()) e he (mK ()),fun x y hy=>by
      have hy' := (hKer x y).2 hy
      exact congrArg (fun s : Set X=>e '' s) (Set.ext (fun _ => ⟨
        fun h=>(K ()).trans ((K ()).symm hy') h,fun h=>(K ()).trans hy' h⟩))⟩
  refine ⟨F,?_⟩
  rintro ⟨g,mg,hg,W,mW,wStd,R,lab,mR,ml,hI,hHalf⟩
  let _ := mW
  let _ := wStd
  apply (hBad g mg hg).2.2 (fun _=>W) (fun _=>R) (fun _=>mR)
  refine ⟨fun _=>lab,fun _=>ml,fun _=>hI,?_⟩
  intro i x q hq₁ hq₂
  cases i
  exact (le_iSup (fun q : {q : Measure (FairTape×FairTape) // q.fst=fair ℕ ∧ q.snd=fair ℕ} =>
    q.val (endExact_mark_error (fun z=>A (g z)) R lab x)) ⟨q,⟨hq₁,hq₂⟩⟩).trans_lt (hHalf x)

end Ordinal

#print axioms fieldcut_constant_event_copy
#print axioms fieldcut_sharp_event_no_mark_copy

end
end InvariantsUniversality.Chapter18
