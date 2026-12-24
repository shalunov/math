import IUEndUniversalTerminalCases
import IUEndUniversalOneBank

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u v w z f g o

def EndUniversalSeparateQuota {X : Type f} [MeasurableSpace X]
    {Z : Type g} [MeasurableSpace Z] {Ω : Type o} [MeasurableSpace Ω] {J : Type v}
    (F : Setoid Z) (E : Setoid X) (K : J→Setoid X) (e : X→FairTape)
    (U : Set J) (ε : J→unitInterval) (C : EndUniversalCalibration Ω) : Prop :=
  ∃ r : Z→X,Measurable r ∧ (∀ x y,F.r x y↔E.r (r x) (r y)) ∧
    ∀ i∈U,∃ μ∈C.Q,∀ z,endUniversal_scaledQuota C.mass (ε i)
      (μ (endUniversal_classReadout C (K i) e (r z)))

/-- The complete variable-threshold criterion for any literal calibrated
label channel on one fixed canonical prefix family. The three equivalent
conditions retain the *actual law*, so the separate-to-shared conclusion
is not merely an equality of values. -/
theorem endUniversal_calibrated_prefixThreshold_iff
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {Z : Type g} [MeasurableSpace Z] [Nonempty Z]
    {Ω : Type o} [MeasurableSpace Ω] {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Setoid X) (F : Setoid Z) (mF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (forward : Chapter1.Reduces (FS M.L a).rel E.r)
    (p : X→(FS M.L a).carrier) (mp : Measurable p) (ep : ∀ x y,E.r x y↔(FS M.L a).rel (p x) (p y))
    (j : J→Ordinal.{u}) (extremal : EndUniversalExtremal (a:=a) M.L S T Q j)
    (U : Set J) (ε : J→unitInterval) (e : X→FairTape) (he : MeasurableEmbedding e)
    (C : EndUniversalCalibration Ω) :
    let K := fun i=>endUniversal_prefixKernel M.L p (j i)
    let crit := EndUniversalThresholdCriterion (a:=a) M.L F U j ε
    (crit↔EndUniversalSharedQuota F E K e U ε C) ∧
    (crit↔EndUniversalSeparateQuota F E K e U ε C) := by
  let L := M.L
  let K := fun i=>endUniversal_prefixKernel L p (j i)
  have hj := extremal.1.1
  have mK (i : J) := endUniversal_prefixKernel_borel L hc p mp (j i)
  have necessary (h : EndUniversalSeparateQuota F E K e U ε C) :
      EndUniversalThresholdCriterion (a:=a) L F U j ε := by
    obtain ⟨r,mr,rr,sc⟩ := h
    exact endUniversal_calibrated_threshold_necessary hc ha L E F p mp ep r mr rr U j hj ε e he C sc
  have weaken (h : EndUniversalSharedQuota F E K e U ε C) :
      EndUniversalSeparateQuota F E K e U ε C := by
    obtain ⟨r,μ,mr,rr,hμ,sc⟩ := h
    exact ⟨r,mr,rr,fun i hi=>⟨μ,hμ,sc i hi⟩⟩
  suffices sufficiency : EndUniversalThresholdCriterion (a:=a) L F U j ε →
      EndUniversalSharedQuota F E K e U ε C from
    ⟨⟨sufficiency,necessary∘weaken⟩,⟨weaken∘sufficiency,necessary⟩⟩
  intro c
  let γ := Chapter1.cut j U
  by_cases endCut : γ=a
  · have smooth : Chapter1.Reduces F.r Cantor.rel := by
      have eq : Chapter1.cut j U=a := endCut
      have h := c.1
      change Chapter1.Reduces F.r (FS L (a-Chapter1.cut j U)).rel at h
      rw [show a-Chapter1.cut j U=0 by rw [eq,Ordinal.sub_self],fs_zero] at h
      exact h
    obtain ⟨g,l,mg,hl,ge,gK⟩ := endUniversal_rawCopy_prefixBounds hc ha M E.r forward p mp ep j hj
    by_cases existsFinite : ∃ m,Chapter1.cut j (EndUniversalBelowCap U ε (m+1))=a
    · exact endUniversal_calibrated_terminal_finite hc ha M E F mF K mK e he C g ge U j l hj hl gK ε
        c.2.1 existsFinite
    · have no (m : ℕ) : Chapter1.cut j (EndUniversalBelowCap U ε m)<a := by
        apply lt_of_le_of_ne (Chapter1.cut_le_height hj _)
        intro h
        cases m with
        | zero =>
          have hEmpty : EndUniversalBelowCap U ε 0=∅ := by
            apply Set.eq_empty_iff_forall_notMem.2
            rintro i ⟨_,k,_,h⟩
            exact (Nat.not_lt_zero k) h
          rw [hEmpty,Chapter1.cut_empty] at h
          exact ha.ne' h.symm
        | succ m => exact existsFinite ⟨m,h⟩
      exact endUniversal_calibrated_terminal_noFinite hc ha M E F mF K mK e he C g mg ge U j l hj hl gK ε
        endCut smooth c.2.2 no
  · have pos : 0<Chapter1.tail a γ := pos_iff_ne_zero.2 (Ordinal.sub_ne_zero_iff_lt.2
      (lt_of_le_of_ne (Chapter1.cut_le_height hj U) endCut))
    have reduces : Chapter1.Reduces F.r (IntervalCode L (ResidualCut a L S T Q U)).rel := by
      rw [← extremal.2 U,IntervalCode,ite_eq_right pos.ne']
      exact c.1
    let := upgradeStandardBorel X
    have kr := endUniversal_prefixKernel_rules L hc ha E.r S T Q p mp ep j extremal.1
    have hKa : Chapter1.AnalyticCoarsenings E.r (fun i=>(K i).r) :=
      ⟨fun i=>(mK i).analyticSet,fun i=>(K i).iseqv,kr.1⟩
    obtain ⟨center,hClass⟩ := actual_conditional_lower_of_canonization hc ha M E.r S T Q
      (actual_analytic_canonization_of_411 hc ha M) forward U (fun i=>(K i).r) hKa kr.2.1
    obtain ⟨r,mr,rr⟩ := reduces.trans hClass
    obtain ⟨μ,hμ,atLabel⟩ := C.attained (e center)
    refine ⟨fun z=>(r z).val,μ,measurable_subtype_coe.comp mr,rr,hμ,?_⟩
    intro i hi z
    have mem : e center∈e '' {x | (K i).r (r z).val x} :=
      ⟨center,(K i).symm ((r z).property i hi),rfl⟩
    have sc : C.mass≤μ (endUniversal_classReadout C (K i) e (r z).val) :=
      atLabel ▸ measure_mono (endUniversal_labelHit_mono C.read (singleton_subset_iff.2 mem))
    by_cases h0 : (ε i).val=0
    · rw [endUniversal_scaledQuota,ite_eq_left h0]
      exact C.positive.trans_le sc
    · rw [endUniversal_scaledQuota,ite_eq_right h0]
      apply le_trans ?_ sc
      have bounded : ENNReal.ofReal (ε i).val≤(1:ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (ε i).property.2
      have mul := (ENNReal.mul_le_mul_iff_left C.positive.ne' C.finite).2 bounded
      rw [one_mul] at mul
      exact mul

#print axioms endUniversal_calibrated_prefixThreshold_iff
end
end InvariantsUniversality.Chapter18
