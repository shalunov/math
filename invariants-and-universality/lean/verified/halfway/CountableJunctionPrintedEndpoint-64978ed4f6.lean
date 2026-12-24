import CountableJunctionHeadline
import IUPrintedSmoothInvariantFullCopy



section
open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry InvariantsUniversality.Transport.Transfer
open scoped ENNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

/-- The physical Cantor phase conclusion with the actual maximizing
feasible law, common erased remainder, and calibrated mixture map. -/
def PrintedPhysicalPhaseSimplex {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    (S : Set (ProbabilityMeasure Ω)) (B : Set Ω) (b : ℝ≥0∞) : Prop :=
  ∃ π∈S, π.toMeasure B=b ∧
    ∃ φ : Ω→Unit ⊕ Stream, ∃ η : Stream→Measure Ω,
      ∃ Q : Stream→ProbabilityMeasure Ω,
      ∃ mQ : Measurable (fun t ↦ (Q t).toMeasure),
      Measurable φ ∧ Measurable η ∧ Continuous Q ∧
      (∀ ν∈S,ν.toMeasure {x | φ x≠Sum.inl ()}≤b) ∧
      (∀ t, Q t∈S ∧ (Q t).toMeasure=π.toMeasure.restrict Bᶜ+η t ∧
        (Q t).toMeasure (φ ⁻¹' {Sum.inr t})=b ∧
        (Q t).toMeasure (φ ⁻¹' {Sum.inl ()})=1-b) ∧
      let mix := phaseMixture Q mQ
      Topology.IsClosedEmbedding mix ∧ (∀ p,mix p∈S) ∧
      (∀ p q ν : ProbabilityMeasure Stream, ∀ a c : ℝ≥0∞,
        ν.toMeasure=a • p.toMeasure+c • q.toMeasure →
        (mix ν).toMeasure=a • (mix p).toMeasure+c • (mix q).toMeasure) ∧
      (∀ p q,signedVariationDistance (mix p).toMeasure (mix q).toMeasure=
        b*signedVariationDistance p.toMeasure q.toMeasure)

/-- Normalizing the signed variation by two gives the same exact scale. -/
theorem phase_totalVariation_normalization {Ω : Type*} [MeasurableSpace Ω]
    (p q : Measure Ω) (r s : Measure Stream) (b : ℝ≥0∞)
    (h : signedVariationDistance p q=b*signedVariationDistance r s) :
    signedVariationDistance p q/2=b*(signedVariationDistance r s/2) := by
  rw [h,div_eq_mul_inv,div_eq_mul_inv,mul_assoc]


end InvariantsUniversality.Transport.CountableJunction
end

section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Quotas
open scoped ENNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [TopologicalSpace (∀ d,X d)] [PolishSpace (∀ d,X d)] [BorelSpace (∀ d,X d)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
theorem EnumeratedJunction.countable_printed_phase_simplex
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (hc : ∀ n,(G.induce (H.head n : Set I)).Connected)
    (hCut : ∀ ε : ℝ≥0∞, 0<ε → ∃ (n : ℕ) (M : ℝ≥0∞), 1≤M ∧ M≠∞ ∧
      replayExcess (actualJunctionFamily C μ)
        (fun π ↦ E.onOriginalCliques.physicalReplay
          (fun j ↦ (μ (E.e j)).toMeasure) (E.headIndex n) π.toMeasure) M≤ε)
    :
    let S := actualJunctionFamily C μ
    let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H.head n)
    let b := ⨆ π : S,π.val.toMeasure B
    0<b → PrintedPhysicalPhaseSimplex S B b := by
  let S := actualJunctionFamily C μ
  let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H.head n)
  let b := ⨆ π : S,π.val.toMeasure B
  change 0<b → PrintedPhysicalPhaseSimplex S B b
  intro hb
  obtain ⟨π,hπ,hπB⟩ := (E.headExcess_attainment μ hG hRI cov hCons hc).2 (by
    intro ε hε
    obtain ⟨n,M,_,hM,he⟩ := hCut ε hε
    exact ⟨n,M,hM,he⟩)
  change π.toMeasure B=b at hπB
  have hmax (ν : ProbabilityMeasure (∀ d,X d)) (hν : ν∈S) :
      ν.toMeasure B≤π.toMeasure B := by
    rw [hπB]
    exact le_iSup (fun ν : S ↦ ν.val.toMeasure B) ⟨ν,hν⟩
  have hbp : 0<π.toMeasure B := by rwa [hπB]
  refine ⟨π,hπ,hπB,?_⟩
  rw [← hπB]
  exact countable_calibrated_physical_simplex μ H.head hG hRI cov H.mono hc π hπ hbp hmax

#print axioms EnumeratedJunction.countable_printed_phase_simplex

end InvariantsUniversality.Transport.CountableJunction
end

section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Quotas
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Fintype I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [TopologicalSpace (∀ d,X d)] [PolishSpace (∀ d,X d)] [BorelSpace (∀ d,X d)]
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
theorem finite_printed_phase_simplex
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (default : ∀ d,X d) (r : I)
    :
    let S := actualJunctionFamily C μ
    let B := junctionBadEvent G C (fun j ↦ (μ j).toMeasure)
    let b := ⨆ π : S,π.val.toMeasure B
    0<b → PrintedPhysicalPhaseSimplex S B b := by
  let _ : Fintype (JunctionWitness G) := by
    unfold JunctionWitness
    exact Fintype.ofFinite _
  let m (j : I) := (μ j).toMeasure
  let S := actualJunctionFamily C μ
  let B := junctionBadEvent G C m
  let b := ⨆ π : S,π.val.toMeasure B
  have hDef := actual_finite_junction_defect hG C hRI cov μ hCons default r
  obtain ⟨π,hπ,hπB⟩ := hDef.2.1
  change π.toMeasure B=b at hπB
  change 0<b → PrintedPhysicalPhaseSimplex S B b
  intro hb
  let H : ℕ → Finset I := fun _ ↦ Finset.univ
  let V := (Finset.univ : Finset I)
  let iEq : ↥(V : Set I) ≃ I := ⟨Subtype.val,fun i ↦ ⟨i,by simp [V]⟩,
    fun x ↦ Subtype.ext rfl,fun _ ↦ rfl⟩
  let iIso : G.induce (V : Set I) ≃g G := ⟨iEq,Iff.rfl⟩
  have hc (n : ℕ) : (G.induce (H n : Set I)).Connected := iIso.connected_iff.2 hG.connected
  have he : headBad C m G V=B := by
    ext x
    rw [head_bad_iff_no_allowed C m hG V (hc 0),
      actual_bad_event_iff_no_allowed_root hG C m]
    apply not_congr
    constructor
    · rintro ⟨s,hs⟩
      exact ⟨s.val,fun u v hA hD ↦ hs ⟨u,by simp [V]⟩ ⟨v,by simp [V]⟩ hA hD⟩
    · rintro ⟨s,hs⟩
      exact ⟨⟨s,by simp [V]⟩,fun u v hA hD ↦ hs u.val v.val hA hD⟩
  have hB : (⋃ n,headBad C m G (H n))=B := by
    simp [H,show headBad C m G Finset.univ=B from he,Set.iUnion_const]
  have hmax (ν : ProbabilityMeasure (∀ d,X d)) (hν : ν∈S) :
    ν.toMeasure (⋃ n,headBad C m G (H n))≤π.toMeasure (⋃ n,headBad C m G (H n)) := by
    rw [hB,hπB]
    exact le_iSup (fun ν : S ↦ ν.val.toMeasure B) ⟨ν,hν⟩
  have hbπ : 0<π.toMeasure (⋃ n,headBad C m G (H n)) := by rwa [hB,hπB]
  let B' := ⋃ n,headBad C m G (H n)
  have hpB : π.toMeasure B'=b := by rw [show B'=B from hB,hπB]
  have hw := countable_calibrated_physical_simplex μ H hG hRI cov
      (fun _ _ _ ↦ le_rfl) hc π hπ hbπ hmax
  dsimp only at hw
  refine ⟨π,hπ,hπB,?_⟩
  rw [←hB,←hpB]
  exact hw

#print axioms finite_printed_phase_simplex

end InvariantsUniversality.Transport.CountableJunction
end

open Set Function Ordinal MeasureTheory MeasurableSpace
open InvariantsUniversality.Chapter4 InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Transport.Transfer
open scoped ENNReal Classical
namespace InvariantsUniversality.Transport.CountableJunction

universe ux

abbrev Profile := Finset ℕ→ℝ≥0∞

theorem ordinal_profile_full_copy
    {a : Ordinal.{ux}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (E : Setoid Z)
    (hE : Chapter1.Reduces (FS M.L a).rel E.r ∧ Chapter1.Reduces E.r (FS M.L a).rel) :
    FullCopyScoreHomogeneity E (fun D : FullPhysicalParameterCopy E ↦ D.val) ∧
      ∀ c : FullPhysicalParameterCopy E,
        Uncountable (Quotient (Setoid.comap (Subtype.val : c.val→Z) E)) := by
  have hEmbed : Chapter1.Reduces (Eq : Stream→Stream→Prop) E.r := by
    apply Chapter1.Reduces.trans ?_ hE.1
    have hOld := fsMono M.L a hc 0 zero_le
    rw [fs_zero] at hOld
    exact hOld
  obtain ⟨e,me,he⟩ := hEmbed
  refine ⟨?_,fun c ↦ fullCopy_has_uncountably_many_classes E e (fun x y ↦ (he x y).2) c⟩
  apply fullCopyScoreHomogeneity_of_smooth_fibers E
  intro f mf hf
  let c : Profile→(ℕ→Bool) := mapNatBool Profile
  have mc : Measurable c := measurable_mapNatBool Profile
  have hc' : Injective c := injective_mapNatBool Profile
  obtain ⟨z,j,mj,hj⟩ := printed_profile_full_fiber hc ha M E hE (c ∘ f)
    (mc.comp mf) (fun x y h ↦ congrArg c (hf x y h))
  let q (x : {x | (c ∘ f) x=(c ∘ f) z}) : {x | f x=f z} :=
    ⟨x.val,hc' x.property⟩
  have mq : Measurable q := measurable_subtype_coe.subtype_mk
  exact ⟨z,q ∘ j,mq.comp mj,fun x y ↦ hj x y⟩

#print axioms ordinal_profile_full_copy

end InvariantsUniversality.Transport.CountableJunction

section

open Set Function Ordinal MeasureTheory MeasurableSpace ProbabilityTheory
open InvariantsUniversality.Chapter4 InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Transport.Transfer InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory Classical Topology

namespace InvariantsUniversality.Transport.CountableJunction

universe ux

section

variable {I V : Type*} [Countable I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [TopologicalSpace (∀ d,X d)] [PolishSpace (∀ d,X d)] [BorelSpace (∀ d,X d)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]

theorem EnumeratedJunction.printed_countable_junction_common_copy_regret
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (hr : ∀ n,r∈H.head n) (hc : ∀ n,(G.induce (H.head n : Set I)).Connected)
    (default : ∀ d,X d)
    (hCut : ∀ ε : ℝ≥0∞, 0<ε → ∃ (n : ℕ) (M : ℝ≥0∞), 1≤M ∧ M≠∞ ∧
      replayExcess (actualJunctionFamily C μ)
        (fun π ↦ E.onOriginalCliques.physicalReplay
          (fun j ↦ (μ (E.e j)).toMeasure) (E.headIndex n) π.toMeasure) M≤ε)
    (F : Setoid Z) (hF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    {a : Ordinal.{ux}} (hCount : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    (hDegree : Chapter1.Reduces (FS M.L a).rel F.r ∧ Chapter1.Reduces F.r (FS M.L a).rel) :
    let S := actualJunctionFamily C μ
    let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H.head n)
    let b := ⨆ π : S,π.val.toMeasure B
    let loss (R : InvariantRewardBank (Ω := ∀ d,X d) F) :=
      ⨅ c : FullPhysicalParameterCopy F, ⨅ π : S, actualCommonCopyRegret S R c.val π.val
    ((⨆ R,loss R)=b ∧
      (0<b → ∃ R, (∀ z x,(R.reward z).val x=0 ∨ (R.reward z).val x=1) ∧
        (∀ z,IsGreatest ((fun π ↦ Quotas.scoreRead π (R.reward z)) '' S) b) ∧ loss R=b)) ∧
      (0<b → PrintedPhysicalPhaseSimplex S B b) := by
  obtain ⟨hHom,hMany⟩ := ordinal_profile_full_copy hCount ha M F hDegree
  exact ⟨E.countable_exact_regret_of_ordinal μ hG hRI cov hCons hr hc default hCut
    F hF Subtype.val hHom hMany,E.countable_printed_phase_simplex μ hG hRI cov hCons hc hCut⟩

end

section

variable {I V : Type*} [Fintype I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [TopologicalSpace (∀ d,X d)] [PolishSpace (∀ d,X d)] [BorelSpace (∀ d,X d)]
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]

theorem printed_finite_junction_common_copy_regret
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (default : ∀ d,X d) (r : I)
    (F : Setoid Z) (hF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    {a : Ordinal.{ux}} (hCount : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    (hDegree : Chapter1.Reduces (FS M.L a).rel F.r ∧ Chapter1.Reduces F.r (FS M.L a).rel) :
    let S := actualJunctionFamily C μ
    let B := junctionBadEvent G C (fun j ↦ (μ j).toMeasure)
    let b := ⨆ π : S,π.val.toMeasure B
    let loss (R : InvariantRewardBank (Ω := ∀ d,X d) F) :=
      ⨅ c : FullPhysicalParameterCopy F, ⨅ π : S, actualCommonCopyRegret S R c.val π.val
    ((⨆ R,loss R)=b ∧
      (0<b → ∃ R, (∀ z x,(R.reward z).val x=0 ∨ (R.reward z).val x=1) ∧
        (∀ z,IsGreatest ((fun π ↦ Quotas.scoreRead π (R.reward z)) '' S) b) ∧ loss R=b)) ∧
      (0<b → PrintedPhysicalPhaseSimplex S B b) := by
  obtain ⟨hHom,hMany⟩ := ordinal_profile_full_copy hCount ha M F hDegree
  exact ⟨finite_exact_regret_of_ordinal μ hG hRI cov hCons default r F hF Subtype.val hHom hMany,
    finite_printed_phase_simplex μ hG hRI cov hCons default r⟩

end

#print axioms EnumeratedJunction.printed_countable_junction_common_copy_regret
#print axioms printed_finite_junction_common_copy_regret

end InvariantsUniversality.Transport.CountableJunction

end
