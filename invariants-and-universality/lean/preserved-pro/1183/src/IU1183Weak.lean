module
public import BestApproximations
public import IU1183Zero
import all BestApproximations
import all FiniteRankClassification
import all MeasureGeometry
import all Solution
@[expose] public section

namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open scoped ENNReal NNReal BigOperators SignedVariation Topology
set_option maxHeartbeats 800000

universe u
variable {S : Type u} {X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y → Measure S} [∀ i, IsFiniteMeasure (P i)]

/-- The actual affine-extreme measures, in the signed band with the variation norm.
    Duplicate indices in the original family do not duplicate a boundary point. -/
def normBoundary (P : Y → Measure S) [∀ i, IsFiniteMeasure (P i)] :
    Set (signedGeneratedBand P) :=
  {z | ∃ i, AffineExtremeLift (range P) (P i) ∧ signedPhysicalRow P i = z}

/-- The same boundary in the Banach weak topology of the signed band. -/
def weakBoundary (P : Y → Measure S) [∀ i, IsFiniteMeasure (P i)] :
    Set (WeakSpace ℝ (signedGeneratedBand P)) :=
  toWeakSpace ℝ (signedGeneratedBand P) '' normBoundary P

theorem subsingleton_normBoundary_iff :
    Subsingleton (normBoundary P) ↔
    ∀ i j, AffineExtremeLift (range P) (P i) → AffineExtremeLift (range P) (P j) →
      P i = P j := by
  constructor
  · intro h i j hi hj
    have h₁ := h.elim (⟨_,i,hi,rfl⟩ : normBoundary P) (⟨_,j,hj,rfl⟩ : normBoundary P)
    exact finite_toSignedMeasure_injective (congrArg Subtype.val (congrArg Subtype.val h₁))
  · intro h
    constructor
    rintro ⟨_,i,hi,rfl⟩ ⟨_,j,hj,rfl⟩
    exact Subtype.ext (Subtype.ext (Measure.toSignedMeasure_congr (h i j hi hj)))

variable {p : S → X} (hp : Measurable p)
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem normBoundary_eq_trace : normBoundary P = tracePhysicalRows P p := by
  ext z
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,(actualLift_affineExtreme_iff_trace hp hP hFull i).mp hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.1,(actualLift_affineExtreme_iff_trace hp hP hFull i.1).mpr i.2,rfl⟩

/-- The identity on physical laws gives a homeomorphism. There is no countability,
    nonatomicity or separability hypothesis. -/
def normWeakHomeomorph (hp : Measurable p) (hP : ∀ i, (P i).map p = μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) :
    normBoundary P ≃ₜ weakBoundary P := by
  classical
  let T := toWeakSpace ℝ (signedGeneratedBand P)
  let e : normBoundary P ≃ weakBoundary P := Equiv.Set.image T _ T.injective
  refine ⟨e, ?_, ?_⟩
  · exact ((toWeakSpaceCLM ℝ (signedGeneratedBand P)).continuous.comp
      continuous_subtype_val).subtype_mk _
  · choose r hr he using fun y : weakBoundary P =>
      (show ∃ i, AffineExtremeLift (range P) (P i) ∧
        signedPhysicalRow P i = (e.symm y).1 from (e.symm y).2)
    have ht (y : weakBoundary P) : T (signedPhysicalRow P (r y)) = y.1 :=
      (congrArg T (he y)).trans (congrArg Subtype.val (e.apply_symm_apply y))
    apply continuous_iff_continuousAt.2
    intro y
    let i : TraceLiftIndex P p := ⟨r y,(actualLift_affineExtreme_iff_trace hp hP hFull _).mp (hr y)⟩
    have hh := (traceExtreme_weak_tendsto_iff_norm hp hP i (𝓝 y) r).mp (by
      change Tendsto (fun w => T (signedPhysicalRow P (r w))) (𝓝 y)
        (𝓝 (T (signedPhysicalRow P (r y))))
      simp only [ht]
      exact continuous_subtype_val.tendsto y)
    apply tendsto_subtype_rng.2
    change Tendsto (fun w => signedPhysicalRow P (r w)) (𝓝 y)
      (𝓝 (signedPhysicalRow P (r y))) at hh
    simp only [he] at hh
    exact hh

@[simp] theorem normWeakHomeomorph_apply (z : normBoundary P) :
    (normWeakHomeomorph hp hP hFull z).1 = toWeakSpace ℝ (signedGeneratedBand P) z.1 := rfl

include hp hP hFull in
theorem boundary_point_iff :
    (Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (weakBoundary P ≃ₜ Unit)) ↔
      (∃ i, AffineExtremeLift (range P) (P i)) ∧
      ∀ i j, AffineExtremeLift (range P) (P i) → AffineExtremeLift (range P) (P j) →
        P i = P j := by
  constructor
  · rintro ⟨⟨e⟩,_⟩
    obtain ⟨i,hi,_⟩ := (e.symm ()).2
    exact ⟨⟨i,hi⟩,subsingleton_normBoundary_iff.mp
      ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩⟩
  · rintro ⟨⟨i,hi⟩,h⟩
    let z : normBoundary P := ⟨_,i,hi,rfl⟩
    let e : normBoundary P ≃ₜ Unit :=
      ⟨⟨fun _ => (),fun _ => z,fun x => (subsingleton_normBoundary_iff.mpr h).elim z x,
        fun x => Subsingleton.elim _ x⟩,continuous_const,continuous_const⟩
    exact ⟨⟨e⟩,⟨(normWeakHomeomorph hp hP hFull).symm.trans e⟩⟩

include hp hP hFull in
/-- On the nonempty boundary, the one-point case in both topologies is
exactly the vanishing of the multiplicity-at-least-two region of type zero. -/
theorem boundary_point_iff_typeZero (x : normBoundary P) :
    ∃ b : X → Cardinal.{u}, PrintedLocalCardinalField p μ (typeZeroRows P p) b ∧
      ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (weakBoundary P ≃ₜ Unit)) ↔
        μ {t | 2 ≤ b t} = 0) := by
  obtain ⟨i,hi,_⟩ := x.2
  obtain ⟨b,hb,h⟩ := point_iff_typeZero hp hP hFull ⟨i,hi⟩
  refine ⟨b,hb,?_⟩
  rw [boundary_point_iff hp hP hFull,← h]
  exact ⟨And.right,fun u => ⟨⟨i,hi⟩,u⟩⟩

include hp hP hFull in
/-- The signed variation norm is twice the printed total-variation distance.
On the singular cut the deterministic laws disagree, and off it they agree. -/
theorem norm_distance_disagreement (i j : Y)
    (hi : AffineExtremeLift (range P) (P i)) (hj : AffineExtremeLift (range P) (P j)) :
    ∃ E : Set X, MeasurableSet E ∧
      ((P i).restrict (p ⁻¹' E)).MutuallySingular ((P j).restrict (p ⁻¹' E)) ∧
      (P i).restrict (p ⁻¹' Eᶜ) = (P j).restrict (p ⁻¹' Eᶜ) ∧
      overlapDistance (P i) (P j) = μ.real E ∧
      dist (signedPhysicalRow P i) (signedPhysicalRow P j) = 2 * μ.real E := by
  obtain ⟨E,mE,hs,he⟩ := trace_split hp (hP i) (hP j)
    ((actualLift_affineExtreme_iff_trace hp hP hFull i).mp hi)
    ((actualLift_affineExtreme_iff_trace hp hP hFull j).mp hj)
  have hd := overlap_of_split hp (hP i) mE hs he
  exact ⟨E,mE,hs,he,hd,by rw [signedPhysicalRow_dist_twice_overlap hp hP,hd]⟩

#print axioms boundary_point_iff_typeZero
#print axioms norm_distance_disagreement
#print axioms normWeakHomeomorph
#print axioms boundary_point_iff
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
