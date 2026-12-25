module
public import IU1183Reduced
public import IU1183Ambient
public import IU1183Occurrence
import all IU1183WeakStar
import all MeasureGeometry
import all BestApproximations
import all FiniteRankClassification
import all Solution
@[expose] public section
open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal Cardinal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals ChangingBase1143 EventMeasureAlgebra
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 1400000
universe u
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The atomlessness needed for a general base. -/
def Splittable (μ : Measure X) : Prop :=
  ∀ D : Set X, MeasurableSet D → 0 < μ.real D →
    ∃ C : Set X, MeasurableSet C ∧ C ⊆ D ∧ 0 < μ.real C ∧ μ.real C < μ.real D

theorem split_of_dense (h : DenselyOrdered (EventMeasureAlgebra μ)) : Splittable μ := by
  intro D mD hD
  let d := ofSet μ mD
  have pos : ⊥ < d := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    rw [← eventMass_ofSet μ mD,show ofSet μ mD = ⊥ from he,eventMass_bot] at hD
    exact lt_irrefl _ hD
  obtain ⟨a,ha,had⟩ := exists_between pos
  have he : ofSet μ ((rep_measurable a).inter mD) = a := by
    rw [← ofSet_inf μ (rep_measurable a) mD,event_ofRep]
    exact inf_eq_left.mpr had.le
  refine ⟨_,(rep_measurable a).inter mD,inter_subset_right,?_⟩
  rw [← eventMass_ofSet μ ((rep_measurable a).inter mD),he,← eventMass_ofSet μ mD,
    ← eventMass_bot μ]
  exact ⟨eventMass_strictMono μ ha,eventMass_strictMono μ had⟩

omit [IsFiniteMeasure μ] in
theorem Splittable.restrict (h : Splittable μ) {B : Set X} (mB : MeasurableSet B) :
    Splittable (μ.restrict B) := by
  intro D mD hD
  rw [measureReal_restrict_apply mD] at hD
  obtain ⟨C,mC,hC,hp,hl⟩ := h _ (mD.inter mB) hD
  refine ⟨C,mC,hC.trans inter_subset_left,?_⟩
  rw [measureReal_restrict_apply mC,measureReal_restrict_apply mD,
    inter_eq_self_of_subset_left (hC.trans inter_subset_right)]
  exact ⟨hp,hl⟩

variable {S : Type u} {Y : Type*} [MeasurableSpace S] {P : Y → Measure S}
  [∀ i,IsFiniteMeasure (P i)] {p : S → X}

/-- The intermediate conclusion of the first paragraph of the proof. The
nontrivial factors have nonzero finite atomless measures and the printed
discrete cardinalities. The homeomorphisms agree on each signed law. -/
def StratumModels (P : Y → Measure S) [∀ i, IsFiniteMeasure (P i)] (p : S → X)
    (μ : Measure X) [IsFiniteMeasure μ] : Prop :=
  ∃ b : X → Cardinal.{u}, PrintedLocalCardinalField p μ (typeZeroRows P p) b ∧
    Countable (Varying μ b) ∧
    (∀ i : Varying μ b, let ν := μ.restrict {x | b x = i.1.1}
      0 < ν univ ∧ Splittable ν ∧ 2 ≤ i.1.1 ∧ #i.1.1.ord.ToType = i.1.1) ∧
    (∃ e : ReducedProduct μ b ≃ₜ normBoundary P,
      ∃ w : ReducedProduct μ b ≃ₜ ambientWeakBoundary P,
        ∀ v, (w v).1 = toWeakSpace ℝ (SignedMeasure S) (e v).1.1) ∧
    (IsEmpty (Varying μ b) ↔ μ {x | 2 ≤ b x} = 0) ∧
    ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (ambientWeakBoundary P ≃ₜ Unit)) ↔
        μ {x | 2 ≤ b x} = 0)

theorem stratum_models (hp : Measurable p) (hP : ∀ i, (P i).map p = μ)
    (hc : GeneratedCompleteLiftFamily P p μ) (ha : Splittable μ) (z : normBoundary P) :
    StratumModels P p μ := by
  obtain ⟨b,hb,ct,⟨e⟩,_,he,hu⟩ := extreme_reduced hp hP hc z
  let f := weakAmbientHomeomorph P
  refine ⟨b,hb,ct,?_,⟨e,(e.trans (normWeakHomeomorph hp hP hc)).trans f,fun _ => rfl⟩,he,?_⟩
  · intro i
    refine ⟨?_,ha.restrict (hb.measurable (t := {i.1.1}) trivial),i.2,Cardinal.mk_ord_toType _⟩
    rw [Measure.restrict_apply_univ]
    exact pos_iff_ne_zero.mpr i.1.2.1
  · rw [← hu]
    exact and_congr_right fun _ =>
      ⟨fun ⟨g⟩ => ⟨f.trans g⟩,fun ⟨g⟩ => ⟨f.symm.trans g⟩⟩

theorem atomless_band {I : Type*} (G : I → Measure S) [∀ i, IsFiniteMeasure (G i)]
    (hp : Measurable p) (ha : Splittable μ) (z : normBoundary (allFullBandLiftLaw G p μ)) :
    StratumModels (allFullBandLiftLaw G p μ) p μ :=
  stratum_models hp (fun i => i.2) (allFullBandLiftLaw_complete G p μ) ha z

theorem atomless_charge {Ω : Type u} {A B : ConcreteSetAlgebra Ω}
    (m : FinitePositiveEventCharge A) [NullSingletonClass (stoneLaw m)]
    (h : A.events ⊆ B.events) :
    Nonempty (normBoundary (liftLaw m h)) ∧
    StratumModels (liftLaw m h) (rawStoneRestrict A h) (stoneLaw m) := by
  let : (stoneLaw m).Regular := (rawChargeRadon m).2
  have hn := (charge_boundary m h).1
  exact ⟨hn,stratum_models (rawStoneRestrict A h).continuous.measurable (lift_marginal m h)
    (lift_complete m h) (split_of_dense (event_denselyOrdered _ (rawStoneHat_basis_all_clopens A)))
      hn.some⟩

#print axioms atomless_charge
#print axioms atomless_band
#print axioms stratum_models
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
