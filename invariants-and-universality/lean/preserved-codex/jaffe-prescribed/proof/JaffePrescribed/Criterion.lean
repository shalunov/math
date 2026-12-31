module
public import Jaffe.Equivalence
public import JaffeInvariantEntropyFinal
import all JaffeInvariantEntropyFinal

/-!
The prescribed Borel subfield question in Jaffe §1.4, for a Borel
equivalence relation on a standard Borel space. The left side is the
original all-priors max/min definition from the entropy chapter.
-/
public section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open InvariantsUniversality.Transport
open InvariantsUniversality.Transport.EntropyEnvelope
open InvariantsUniversality.Transport.InvariantEntropy
open InvariantsUniversality.InvariantChoice.ObservableOrder

namespace InvariantsUniversality.InvariantChoice.Jaffe.Prescribed

variable {X : Type*} [F : MeasurableSpace X] {R : X → X → Prop}

/-- The invariant Borel subfield, with invariance required on every edge. -/
@[expose] def invariants (R : X → X → Prop) : InvariantEntropy.Subfield F :=
  ⟨{ MeasurableSet' := fun A => MeasurableSet A ∧
        ∀ x y, R x y → (x ∈ A ↔ y ∈ A)
     measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩
     measurableSet_compl := fun _ h => ⟨h.1.compl,fun x y hxy => not_congr (h.2 x y hxy)⟩
     measurableSet_iUnion := fun A h =>
       ⟨MeasurableSet.iUnion (fun n => (h n).1),fun x y hxy => by
         simp only [mem_iUnion]
         exact exists_congr (fun n => (h n).2 x y hxy)⟩ },fun _ h => h.1⟩

theorem mem_invariants {A : Set X} :
    @MeasurableSet X (invariants R).val A ↔
      MeasurableSet A ∧ ∀ x y, R x y → (x ∈ A ↔ y ∈ A) := Iff.rfl

/-- A single version can be used simultaneously for any two fixed marginals.
Conditioning their sum on the whole space is normalization by its total mass. -/
theorem simultaneous_version {A : Set X} (H : InvariantEntropy.Subfield F)
    (hv : ∀ P : Measure X, IsProbabilityMeasure P →
      ∃ S : Set X, @MeasurableSet X H.val S ∧ A =ᵐ[P] S)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ S : Set X, @MeasurableSet X H.val S ∧ A =ᵐ[μ] S ∧ A =ᵐ[ν] S := by
  have hp : (μ + ν) univ ≠ 0 := by simp
  obtain ⟨S,hS,h⟩ := hv _ (cond_isProbabilityMeasure hp)
  have hm : A =ᵐ[μ + ν] S := h.filter_mono absolutelyContinuous_cond_univ.ae_le
  exact ⟨S,hS,ae_add_measure_iff.mp hm⟩

/-- Point masses force every prescribed event to be constant on each edge. -/
theorem subfield_le_invariants (hm : MeasurableSet {z : X × X | R z.1 z.2})
    (H : InvariantEntropy.Subfield F) (hd : allPriorsOriginalJaffeStrongDual R H) :
    H.val ≤ (invariants R).val := by
  intro A hA
  refine mem_invariants.mpr ⟨H.property _ hA,?_⟩
  intro x y hxy
  let μ : ProbabilityMeasure X := ⟨Measure.dirac x,inferInstance⟩
  let ν : ProbabilityMeasure X := ⟨Measure.dirac y,inferInstance⟩
  let p : EntropyCouplings μ.val ν.val :=
    ⟨(Measure.dirac x).prod (Measure.dirac y), Measure.fst_prod, Measure.snd_prod⟩
  obtain ⟨v,hmax,hmin⟩ := hd μ ν
  have hv : ENNReal.ofReal |μ.val.real A - ν.val.real A| ≤
      1 - p.val {z : X × X | R z.1 z.2} :=
    (hmax.2 ⟨A,hA,rfl⟩).trans (hmin.2 (mem_range_self p))
  have he : p.val {z : X × X | R z.1 z.2} = 1 := by
    change ((Measure.dirac x).prod (Measure.dirac y)) _ = _
    rw [Measure.dirac_prod_dirac, Measure.dirac_apply' _ hm, indicator_of_mem (show (x,y) ∈ {z : X × X | R z.1 z.2} from hxy)]
    rfl
  rw [he,tsub_self] at hv
  change ENNReal.ofReal |(Measure.dirac x).real A - (Measure.dirac y).real A| ≤ 0 at hv
  have hB : MeasurableSet A := H.property _ hA
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [measureReal_def,Measure.dirac_apply' _ hB,hx,hy] at hv ⊢

/-- Convert the real complement mass to the original ENNReal loss. -/
theorem original_loss {μ ν : Measure X} [IsProbabilityMeasure μ]
    (hm : MeasurableSet {z : X × X | R z.1 z.2})
    (p : ObservableCoupling μ ν) :
    ENNReal.ofReal (p.law.real {z : X × X | R z.1 z.2}ᶜ) =
      1 - p.law {z : X × X | R z.1 z.2} := by
  have hp : IsProbabilityMeasure p.law := ⟨by
    rw [← Measure.fst_univ,p.first,measure_univ]⟩
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    measure_compl hm (measure_ne_top _ _),measure_univ]

/-- The two attained extrema in Jaffe (1.4), for all probability marginals,
are equivalent to the pointwise inclusion and the event-version condition.
The representative may depend on the ambient Borel probability. -/
theorem prescribed_iff [StandardBorelSpace X]
    (hm : MeasurableSet {z : X × X | R z.1 z.2}) (he : Equivalence R)
    (H : InvariantEntropy.Subfield F) :
    allPriorsOriginalJaffeStrongDual R H ↔
      H.val ≤ (invariants R).val ∧
      ∀ (P : Measure X) [IsProbabilityMeasure P] (A : Set X),
        MeasurableSet A → (∀ x y, R x y → (x ∈ A ↔ y ∈ A)) →
          ∃ S : Set X, @MeasurableSet X H.val S ∧ A =ᵐ[P] S := by
  constructor
  · intro hd
    refine ⟨subfield_le_invariants hm H hd,?_⟩
    intro P _ A hA hInv
    exact prescribed_field_saturated_event_version H
      (original_strong_dual_gives_attained_event hm H hd) P A hA hInv
  rintro ⟨hle,hv⟩ μ ν
  have hμ := μ.property
  have hν := ν.property
  obtain ⟨t,hmin,hmax⟩ := borel_conjecture_1_1 _ hm he μ.val ν.val
  obtain ⟨A,hA,hInv,hAt⟩ := hmax.1
  obtain ⟨S,hS,eμ,eν⟩ := simultaneous_version H (fun P hp => hv P A hA hInv) μ.val ν.val
  refine ⟨ENNReal.ofReal t, ⟨⟨S,hS,?_⟩,?_⟩,⟨?_,?_⟩⟩
  · rw [← measureReal_congr eμ,← measureReal_congr eν,hAt]
  · rintro _ ⟨B,hB,rfl⟩
    exact ENNReal.ofReal_le_ofReal (hmax.2 ⟨B,(mem_invariants.mp (hle _ hB)).1,
      (mem_invariants.mp (hle _ hB)).2,rfl⟩)
  · obtain ⟨p,hp⟩ := hmin.1
    refine ⟨⟨p.law,p.first,p.second⟩,?_⟩
    exact (original_loss hm p).symm.trans (congrArg ENNReal.ofReal hp)
  · rintro _ ⟨q,rfl⟩
    let p : ObservableCoupling μ.val ν.val := ⟨q.val,q.property.1,q.property.2⟩
    exact (ENNReal.ofReal_le_ofReal (hmin.2 (mem_range_self p))).trans_eq (original_loss hm p)

end InvariantsUniversality.InvariantChoice.Jaffe.Prescribed
