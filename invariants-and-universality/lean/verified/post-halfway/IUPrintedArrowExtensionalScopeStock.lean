import IUPrintedTheorem4510Stock
import IUPrintedLimitTransferSaturationStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open ErasureNames DegreeOrdinal Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
variable {a : Ordinal.{u}} {X : Type v} [MeasurableSpace X]
variable (p : ℕ) (A : DegreeCNF a) (F : X→X→Prop)

theorem arrow_exceptional_iff_printed :
    arrowExceptional p A ↔
      ∃ γ : Ordinal.{u},sums A.exponents=arrowNaturalMultiple p γ ∧
        0<sums A.exponents ∧ A.tail%p=1 := by
  constructor
  · intro h
    exact ⟨arrowGamma p A,(arrowHeight_divisible_head p A h.1).1,h.2⟩
  · rintro ⟨γ,h,hl,hn⟩
    refine ⟨fun d _=>?_,hl,hn⟩
    have hh := arrowNaturalMultiple_coeff p γ d
    rw [←h,arrowCanon_sums A.descending] at hh
    exact ⟨_,hh⟩

/-- The accepted equivalence can, if desired, be stated with
extensional membership bits at every ordinary output rank. -/
def ArrowExtensionalClassification : Prop :=
  ∃ G : X→RawPlacementPresentation (arrowHeight p a),Measurable G ∧
    (∀ x y,F x y↔PlacementEq (G x) (G y)) ∧
    (∀ x y k,PlacementFirstDifference (G x) (G y) k→
      ¬PlacementRosterLe (G x) (G y) k ∧ ¬PlacementRosterLe (G y) (G x) k) ∧
    (arrowExceptional p A→∃ beta : Rank (arrowHeight p a),beta.1=arrowGamma p A ∧
      ∃ schema : ℕ→ℕ→Option (Before beta),SourceUsesTypedPaths schema (range G)) ∧
    (∀ x (r : Rank (arrowHeight p a)),
      (arrowExceptional p A → r.1 ≠ arrowGamma p A) → ExtensionalAt (G x) r)

theorem arrowExtensionalClassification_iff (hc : Countable (Rank a)) (hp : 0<p) :
    ArrowExtensionalClassification p A F ↔ ArrowRawClassification p A F := by
  constructor
  · rintro ⟨G,mG,hE,hI,hPaths,_⟩
    exact ⟨G,mG,hE,hI,hPaths⟩
  · rintro ⟨G,mG,hE,hI,hPaths⟩
    have hBound : arrowHeight p a≤a := by
      have h (d : Ordinal.{u}) : (arrowCanon a).count d ≤ (arrowRepeat p (arrowCanon a)).count d := by
        rw [arrowRepeat_count]
        simpa only [one_mul] using Nat.mul_le_mul_right ((arrowCanon a).count d) (show 1 ≤ p from hp)
      apply (arrowHeight_le_iff p hp a a).mpr
      change a≤sums (arrowRepeat p (arrowCanon a))
      by_contra! hn
      have hh : sums (arrowRepeat p (arrowCanon a))<sums (arrowCanon a) :=
        hn.trans_eq (arrowCanon_sum a).symm
      obtain ⟨d,hd,_⟩ := (arrowCoeffLT_iff_sums_lt (arrowRepeat_pairwise p (arrowCanon_pairwise a))
        (arrowCanon_pairwise a)).mpr hh
      exact hd.not_ge (h d)
    let _ : Countable (Rank (arrowHeight p a)) := (arrowRankInclusion hBound).injective.countable
    by_cases he : arrowExceptional p A
    · obtain ⟨beta,hB,schema,h⟩ := hPaths he
      let g := transferSaturation beta ∘ G
      have hr (x y : X) (q : Rank (arrowHeight p a)) :
          PlacementRosterLe (g x) (g y) q ↔ PlacementRosterLe (G x) (G y) q :=
        transferSaturation_roster beta _ _ q
      refine ⟨g,(transferSaturation_measurable beta).comp mG,?_,?_,?_,?_⟩
      · intro x y
        simpa only [PlacementEq,hr] using hE x y
      · intro x y t
        simpa only [PlacementFirstDifference,hr] using hI x y t
      · intro _
        refine ⟨beta,hB,schema,?_⟩
        rintro _ ⟨x,rfl⟩ i
        obtain ⟨w,hw⟩ := h (G x) (mem_range_self x) i
        exact ⟨w,fun P=>by simpa only [g,Function.comp_apply,transferSaturation,ite_true] using hw P⟩
      · intro x r hd
        exact transferSaturation_extensional beta (G x) r (fun hr => hd he ((congrArg Subtype.val hr).trans hB))
    · let g := saturatedRaw ∘ G
      have hr (x y : X) (q : Rank (arrowHeight p a)) :
          PlacementRosterLe (g x) (g y) q ↔ PlacementRosterLe (G x) (G y) q :=
        rosterLe_saturated _ _ q
      refine ⟨g,saturatedRaw_measurable.comp mG,?_,?_,fun h=>False.elim (he h),?_⟩
      · intro x y
        simpa only [PlacementEq,hr] using hE x y
      · intro x y t
        simpa only [PlacementFirstDifference,hr] using hI x y t
      · exact fun x r _=>saturatedRaw_extensionalBits (G x) r

variable (M : InstantiatedPrintedIntervalTheorem a) [Countable (Rank a)]
variable [StandardBorelSpace X] [Nonempty X]

theorem printed_homogeneous_targets_extensional_4_5_10
    (hp : 2≤p) (hF : Equivalence F) (bF : MeasurableSet {z : X×X | F z.1 z.2}) (ha : 0<a) :
    let c := arrowOneColorTest M p hp A (printedArrowTestPartition p hp A)
    ((∀ q : PrintedInequivalentPair (printedDiagramSpec M.schedule)→Fin p,
        PrintedPairColoringValid M q→PrintedPairRestrictionFor M F 1 q) ↔
      ArrowExtensionalClassification p A F) ∧
    (PrintedPairRestrictionFor M F 1 c ↔ ArrowExtensionalClassification p A F) := by
  obtain ⟨_,ha1,hc⟩ := printed_homogeneous_targets_4_5_10 M p hp A F hF bF ha
  have h := (arrowExtensionalClassification_iff p A F inferInstance (by omega)).symm
  exact ⟨ha1.trans h,hc.trans h⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printed_homogeneous_targets_extensional_4_5_10
