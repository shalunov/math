import IUEndUniversalPhysicalLimit
import IUEndUniversalPositivePrefixUpper
import IUEndUniversalFiniteCaps
import IUEndUniversalExplicitPrefixBank

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
universe u v f g o

def EndUniversalThresholdCriterion {a : Ordinal.{u}} (L : LadderSystem.{u})
    {Z : Type g} [MeasurableSpace Z] {J : Type v} (F : Setoid Z)
    (U : Set J) (j : J→Ordinal.{u}) (ε : J→unitInterval) : Prop :=
  Chapter1.Reduces F.r (FS L (a-Chapter1.cut j U)).rel ∧
  (∀ M,Chapter1.cut j (EndUniversalBelowCap U ε (M+1))=a →
    ¬Nonempty (Fin (M+1) ↪ Quotient F)) ∧
  ((∃ i∈U,j i=a) → Countable (Quotient F))

theorem endUniversal_classReadout_measurable
    {X : Type f} [MeasurableSpace X] {Ω : Type o} [MeasurableSpace Ω]
    (C : EndUniversalCalibration Ω) (K : Setoid X) (e : X→FairTape) (he : MeasurableEmbedding e)
    (mK : MeasurableSet {p : X×X | K.r p.1 p.2}) (x : X) :
    MeasurableSet (endUniversal_classReadout C K e x) :=
  endUniversal_labelHit_measurable C.read C.mread _
    (he.measurableSet_image.2 ((measurable_const.prodMk measurable_id) mK))

theorem endUniversal_classReadout_disjoint
    {X : Type f} {Ω : Type o} [MeasurableSpace Ω]
    (C : EndUniversalCalibration Ω) (K : Setoid X) (e : X→FairTape) (he : Injective e)
    {x y : X} (neq : ¬K.r x y) :
    Disjoint (endUniversal_classReadout C K e x) (endUniversal_classReadout C K e y) := by
  apply endUniversal_labelHit_disjoint C.read
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p,hp,ep⟩ ⟨q,hq,eq⟩
  have pq := he (ep.trans eq.symm)
  exact neq (K.trans hp (K.symm (pq.symm ▸ hq)))

/-- The exact necessary half of all variable thresholds. Only the
successful (nonerased) restrictions are used for countability; no
common reference law, TV topology, or uniform selector is added. -/
theorem endUniversal_calibrated_threshold_necessary
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a) (L : LadderSystem.{u})
    {X : Type f} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z] [Nonempty Z]
    {Ω : Type o} [MeasurableSpace Ω] {J : Type v} (E : Setoid X) (F : Setoid Z)
    (p : X→(FS L a).carrier) (mp : Measurable p) (ep : ∀ x y,E.r x y↔(FS L a).rel (p x) (p y))
    (r : Z→X) (mr : Measurable r) (rr : ∀ x y,F.r x y↔E.r (r x) (r y))
    (U : Set J) (j : J→Ordinal.{u}) (hj : ∀ i,j i≤a) (ε : J→unitInterval)
    (e : X→FairTape) (he : MeasurableEmbedding e) (C : EndUniversalCalibration Ω)
    (h : ∀ i∈U,∃ μ∈C.Q,∀ z,endUniversal_scaledQuota C.mass (ε i)
      (μ (endUniversal_classReadout C (endUniversal_prefixKernel L p (j i)) e (r z)))) :
    EndUniversalThresholdCriterion (a:=a) L F U j ε := by
  classical
  let f := p∘r
  let K (i : J) := endUniversal_prefixKernel L p (j i)
  let A (i : J) (z : Z) := endUniversal_classReadout C (K i) e (r z)
  let front := endUniversal_labelHit C.read Set.univ
  have mA (i : J) (z : Z) : MeasurableSet (A i z) :=
    endUniversal_classReadout_measurable C (K i) e he (endUniversal_prefixKernel_borel L hc p mp (j i)) (r z)
  have inside (i : J) (z : Z) : A i z⊆front := endUniversal_labelHit_mono C.read (subset_univ _)
  have dis (i : J) (x y : Z) (neq : ¬BankPrefix L a (j i) (f x) (f y)) : Disjoint (A i x) (A i y) :=
    endUniversal_classReadout_disjoint C (K i) e he.injective neq
  choose q hq sc using fun i : U=>h i.val i.property
  let ν (i : U) := (q i).restrict front
  have finite (i : U) : IsFiniteMeasure (ν i) := by
    refine ⟨?_⟩
    change (q i).restrict front Set.univ<∞
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact (C.cap _ (hq i)).trans_lt (lt_top_iff_ne_top.2 C.finite)
  have pHit (i : U) (x : Z) : 0<q i (A i.val x) := by
    have hh := sc i x
    by_cases z : (ε i.val).val=0
    · rwa [endUniversal_scaledQuota,ite_eq_left z] at hh
    · rw [endUniversal_scaledQuota,ite_eq_right z] at hh
      exact (ENNReal.mul_pos ((ENNReal.ofReal_pos.2 (lt_of_le_of_ne (ε i.val).property.1 (Ne.symm z))).ne')
        C.positive.ne').trans_le hh
  have pRestr (i : U) (x : Z) : 0<ν i (A i.val x) := by
    change 0<(q i).restrict front (A i.val x)
    rw [Measure.restrict_apply (mA i.val x),inter_eq_left.2 (inside i.val x)]
    exact pHit i x
  have upper := endUniversal_positive_cut_upper hc ha L f (mp.comp mr) U j hj A mA dis ν finite pRestr
  have eF : ∀ x y,F.r x y↔(FS L a).rel (f x) (f y) := fun x y=>(rr x y).trans (ep _ _)
  refine ⟨upper.congr (fun x y=>(eF x y).symm),?_,?_⟩
  · intro M cofinal
    let TF : Setoid Z := ⟨fun x y=>(FS L a).rel (f x) (f y),(FS L a).equiv.comap f⟩
    have same : TF=F := by
      ext x y
      exact (eF x y).symm
    rw [← same]
    apply endUniversal_terminal_cap_of_cofinal_finite_caps ha L f j hj _ cofinal M
    rintro i ⟨hi,m,cap,le⟩
    let q₀ := q ⟨i,hi⟩
    have leM : m≤M := Nat.le_of_lt_succ le
    let T : Setoid Z := ⟨fun x y=>BankPrefix L a (j i) (f x) (f y),(bankPrefixEquiv L a (j i)).comap f⟩
    have m₁ : (1:ℝ≥0∞)< (↑(M+1) : ℝ≥0∞)*ENNReal.ofReal (ε i).val :=
      (endUniversal_above_cap_forces_mass (ε i) cap).trans_le (by
        gcongr)
    have over : C.mass < (↑(M+1) : ℝ≥0∞)*(ENNReal.ofReal (ε i).val*C.mass) := by
      simpa only [one_mul,mul_assoc] using ENNReal.mul_lt_mul_left C.positive.ne' C.finite m₁
    have hit (x : Z) : ENNReal.ofReal (ε i).val*C.mass≤q₀ (A i x) := by
      have z := (endUniversal_cap_some (ε i) cap).1.ne'
      have hh := sc ⟨i,hi⟩ x
      rwa [endUniversal_scaledQuota,ite_eq_right z] at hh
    exact endUniversal_finite_cap_of_disjoint_front T (A i) (mA i) (dis i) q₀ front C.mass
      (ENNReal.ofReal (ε i).val*C.mass) (inside i) (C.cap _ (hq ⟨i,hi⟩)) hit M over
  · rintro ⟨i,hi,eq⟩
    let t : U := ⟨i,hi⟩
    let _ : IsFiniteMeasure (ν t) := finite t
    apply endUniversal_countable_positive_observations F (A i) (mA i) _ (ν t) (pRestr t)
    intro x y h
    apply dis i x y
    intro hK
    rw [eq] at hK
    exact h ((eF x y).2 ((bankPrefix_top ha _ _).1 hK))

#print axioms endUniversal_calibrated_threshold_necessary
end
end InvariantsUniversality.Chapter18
