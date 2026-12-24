import IUEndUniversalLimitThresholdPhase

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u v f o

structure EndUniversalCalibration (Ω : Type o) [MeasurableSpace Ω] where
  read : Ω→Unit⊕FairTape
  mread : Measurable read
  Q : Set (Measure Ω)
  mass : ℝ≥0∞
  positive : 0<mass
  finite : mass≠∞
  closed : ∀ (w : ℕ→ℝ≥0∞) (p : ℕ→Measure Ω),(∑' n,w n)=1 →
      (∀ n,p n∈Q) → (Measure.sum (fun n=>w n • p n))∈Q
  cap : ∀ p∈Q,p (endUniversal_labelHit read Set.univ)≤mass
  attained : ∀ t,∃ p∈Q,p (endUniversal_labelHit read {t})=mass

def endUniversal_scaledQuota (q : ℝ≥0∞) (ε : unitInterval) (d : ℝ≥0∞) : Prop :=
  if ε.val=0 then 0<d else ENNReal.ofReal ε.val*q≤d

theorem endUniversal_scaledQuota_of_quota {q p : ℝ≥0∞} (pos : 0<q) (fin : q≠∞) (ε : unitInterval)
    (h : endUniversal_AtQuota ε p) : endUniversal_scaledQuota q ε (p*q) := by
  by_cases hz : ε.val=0
  · rw [endUniversal_AtQuota,ite_eq_left hz] at h
    rw [endUniversal_scaledQuota,ite_eq_left hz]
    exact ENNReal.mul_pos h.ne' pos.ne'
  · rw [endUniversal_AtQuota,ite_eq_right hz] at h
    rw [endUniversal_scaledQuota,ite_eq_right hz]
    exact (ENNReal.mul_le_mul_iff_left pos.ne' fin).2 h

def endUniversal_classReadout {X : Type f} {Ω : Type o} [MeasurableSpace Ω]
    (C : EndUniversalCalibration Ω) (K : Setoid X) (e : X→FairTape) (x : X) : Set Ω :=
  endUniversal_labelHit C.read (e '' {y | K.r x y})

theorem endUniversal_calibrated_classMixture
    {X : Type f} [MeasurableSpace X] {Ω : Type o} [MeasurableSpace Ω]
    {J : Type v} (C : EndUniversalCalibration Ω) (K : J→Setoid X) (e : X→FairTape)
    (he : MeasurableEmbedding e) (mK : ∀ j,MeasurableSet {p : X×X | (K j).r p.1 p.2})
    (p : ℕ→X) (w : ℕ→ℝ≥0∞) (hw : (∑' n,w n)=1) :
    ∃ μ∈C.Q,∀ j x,μ (endUniversal_classReadout C (K j) e x) =
      (∑' n,if (K j).r x (p n) then w n else 0)*C.mass := by
  classical
  obtain ⟨μ,hμ,score⟩ := endUniversal_calibratedCountableMixture
    C.read C.mread C.Q C.mass C.finite C.closed C.cap C.attained w hw (e∘p)
  refine ⟨μ,hμ,fun j x=>?_⟩
  let A := e '' {y | (K j).r x y}
  have mA : MeasurableSet A := he.measurableSet_image.2 ((measurable_const.prodMk measurable_id) (mK j))
  have eq (n : ℕ) : e (p n)∈A ↔ (K j).r x (p n) := by
    constructor
    · rintro ⟨a,ha,h⟩
      exact he.injective h ▸ ha
    · intro h
      exact ⟨_,h,rfl⟩
  change μ (endUniversal_labelHit C.read A) = _
  rw [score A mA]
  congr 1
  apply tsum_congr
  intro n
  change (if e (p n)∈A then w n else 0) = _
  by_cases h : (K j).r x (p n) <;> simp [eq,h]

/-- Exact binding of the hardest limit case to one original physical
coupling. Proper cuts accept the entire Cantor phase family; a terminal
cut accepts its countable set of actual atoms. -/
theorem endUniversal_calibrated_limit_phase
    {a : Ordinal.{u}} (L : LadderSystem.{u}) (hc : Countable (Iio a)) (ha : IsSuccLimit a)
    (D : DiagramSpec a) {X : Type f} [MeasurableSpace X] {Ω : Type o} [MeasurableSpace Ω]
    {J : Type v} (U : Set J) (E : Setoid X) (K : J→Setoid X)
    (mK : ∀ j,MeasurableSet {p : X×X | (K j).r p.1 p.2})
    (e : X→FairTape) (he : MeasurableEmbedding e)
    (g : Diagram D→X) (mg : Measurable g) (ge : ∀ x y,Prefix D a x y↔E.r (g x) (g y))
    (l : J→Ordinal.{u}) (hl : ∀ i,l i≤a)
    (readK : ∀ i x y,(K i).r (g x) (g y)↔Prefix D (l i) x y)
    (ε : J→unitInterval) (noFiniteCofinal : ∀ M,Chapter1.cut l (EndUniversalBelowCap U ε M)<a)
    (C : EndUniversalCalibration Ω) :
    ∃ (h : FairTape→X) (μ : Measure Ω),Measurable h ∧ (∀ x y,E.r (h x) (h y)↔x=y) ∧ μ∈C.Q ∧
      (∀ i∈U,l i<a→∀ b,endUniversal_scaledQuota C.mass (ε i) (μ (endUniversal_classReadout C (K i) e (h b)))) ∧
      (∀ i∈U,l i=a→∀ n,endUniversal_scaledQuota C.mass (ε i)
        (μ (endUniversal_classReadout C (K i) e (h (endUniversal_denseWords n))))) := by
  classical
  obtain ⟨f,mf,hf,hProper,hFull⟩ := endUniversal_limit_threshold_phase L hc ha D U l hl ε noFiniteCofinal
  let h := g∘f
  obtain ⟨μ,hμ,score⟩ := endUniversal_calibrated_classMixture C K e he mK
    (h∘endUniversal_denseWords) endUniversal_denseWeight endUniversal_denseWeight_sum
  have e₀ (i : J) (b : FairTape) :
      μ (endUniversal_classReadout C (K i) e (h b)) = endUniversal_phaseMass D f (l i) b*C.mass := by
    rw [score,endUniversal_phaseMass]
    congr 1
    apply tsum_congr
    intro n
    have eq : (K i).r (h b) (h (endUniversal_denseWords n))↔Prefix D (l i) (f b) (f (endUniversal_denseWords n)) :=
      readK i _ _
    by_cases z : Prefix D (l i) (f b) (f (endUniversal_denseWords n)) <;> simp [eq,z]
  refine ⟨h,μ,mg.comp mf,fun x y=>(ge _ _).symm.trans (hf x y),hμ,?_,?_⟩
  · intro i hi hl' b
    rw [e₀]
    exact endUniversal_scaledQuota_of_quota C.positive C.finite _ (hProper i hi hl' b)
  · intro i hi hl' n
    rw [e₀]
    exact endUniversal_scaledQuota_of_quota C.positive C.finite _ (hFull i hi hl' n)

#print axioms endUniversal_calibrated_classMixture
#print axioms endUniversal_calibrated_limit_phase
end
end InvariantsUniversality.Chapter18
