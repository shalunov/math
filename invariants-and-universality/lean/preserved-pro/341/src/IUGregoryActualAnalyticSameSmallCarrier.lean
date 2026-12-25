import IUGregoryAnalyticCommitmentSentence

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
universe exactCarrierA exactCarrierB exactCarrierC

/-- Transport the whole relation tape along a bijection of its original
carrier. No unused relation is reset, no commitment is reconstructed,
and no name is chosen for a model other than the original one. -/
def RelationTape.pushOriginalCarrier {D : Type exactCarrierA} {Y : Type exactCarrierB}
    (R : RelationTape D) (e : D≃Y) : RelationTape Y :=
  fun n l t=>R n l (e.symm∘t)

theorem RelationTape.pushOriginalCarrier_at_mapped_tuple
    {D : Type exactCarrierA} {Y : Type exactCarrierB}
    (R : RelationTape D) (e : D≃Y) (n l : ℕ) (t : Fin n→D) :
    R.pushOriginalCarrier e n l (e∘t)↔R n l t := by
  have ht : e.symm∘(e∘t)=t := funext fun i=>e.symm_apply_apply (t i)
  change R n l (e.symm∘(e∘t))↔R n l t
  rw [ht]

theorem RelationTape.pushOriginalCarrier_inverse
    {D : Type exactCarrierA} {Y : Type exactCarrierB}
    (R : RelationTape D) (e : D≃Y) :
    (R.pushOriginalCarrier e).pushOriginalCarrier e.symm=R := by
  funext n l t
  change R n l (e.symm∘(e∘t))=R n l t
  have ht : e.symm∘(e∘t)=t := funext fun i=>e.symm_apply_apply (t i)
  rw [ht]

theorem Formula.realize_pushOriginalCarrier
    {D : Type exactCarrierA} {Y : Type exactCarrierB}
    (R : RelationTape D) (e : D≃Y) {n : ℕ} (p : Formula n) (t : Fin n→D) :
    p.realize R t↔p.realize (R.pushOriginalCarrier e) (e∘t) :=
  Formula.realize_iff_of_surjective R (R.pushOriginalCarrier e) e e.surjective
    (fun _ _=>⟨congrArg e,fun h => e.injective h⟩)
    (fun k l s=>(R.pushOriginalCarrier_at_mapped_tuple e k l s).symm) p t

theorem rawSatisfies_pushOriginalCarrier
    {D : Type exactCarrierA} {Y : Type exactCarrierB}
    (R : RelationTape D) (e : D≃Y) (p : Formula 0) :
    RawSatisfies R p↔RawSatisfies (R.pushOriginalCarrier e) p := by
  have h := Formula.realize_pushOriginalCarrier R e p (Fin.elim0 : Fin 0→D)
  have same : e∘(Fin.elim0 : Fin 0→D)=(Fin.elim0 : Fin 0→Y) :=
    funext (fun i=>Fin.elim0 i)
  rw [same] at h
  exact h

theorem countable_originalCarrier_iff
    {D : Type exactCarrierA} {Y : Type exactCarrierB} (e : D≃Y) :
    Countable D↔Countable Y := by
  constructor
  · intro h
    let _ : Countable D := h
    exact e.symm.injective.countable
  · intro h
    let _ : Countable Y := h
    exact e.injective.countable

theorem modelBits_pushOriginalCarrier
    {D : Type exactCarrierA} {Y : Type exactCarrierB} (R : RelationTape D) (e : D≃Y) :
    modelBits (R.pushOriginalCarrier e)=modelBits R∘e.symm := rfl

theorem modelAsks_pushOriginalCarrier
    {D : Type exactCarrierA} {Y : Type exactCarrierB} (R : RelationTape D) (e : D≃Y)
    (n : ℕ) (t : Fin n→Y) (w : List ℕ) :
    modelAsks (R.pushOriginalCarrier e) n t w↔modelAsks R n (e.symm∘t) w := Iff.rfl

theorem inclusion_read_of_actual_range_equiv
    {D : Type exactCarrierA} (g : D→Cantor) (inj : Injective g) :
    g∘(Equiv.ofInjective g inj).symm=(Subtype.val : range g→Cantor) := by
  funext a
  exact congrArg Subtype.val ((Equiv.ofInjective g inj).apply_symm_apply a)

/-- The exact analytic σ yields a small carrier by renaming every
tuple of the same original tape. The even bit-label read, not the
dense unary-label read, gives this particular range. -/
theorem analyticCommitment_sameModel_on_exact_bitRange
    {D : Type exactCarrierA} (R : RelationTape D) (F : Set ForbiddenCylinder)
    (sat : RawSatisfies R (analyticCommitmentSentence F)) :
    ∃ (e : D≃ range (modelBits R)) (J : RelationTape (range (modelBits R))),
      J=R.pushOriginalCarrier e ∧
      modelBits J=(Subtype.val : range (modelBits R)→Cantor) ∧
      RawSatisfies J (analyticCommitmentSentence F) ∧
      (Countable (range (modelBits R))↔Countable D) := by
  have inj := ((analyticCommitmentSentence_exact R F).mp sat).1
  let e := Equiv.ofInjective (modelBits R) inj
  let J := R.pushOriginalCarrier e
  exact ⟨e,J,rfl,(modelBits_pushOriginalCarrier R e).trans
    (inclusion_read_of_actual_range_equiv (modelBits R) inj),
    (rawSatisfies_pushOriginalCarrier R e _).mp sat,(countable_originalCarrier_iff e).symm⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RelationTape.pushOriginalCarrier_inverse
#print axioms InvariantsUniversality.GregoryFragment.analyticCommitment_sameModel_on_exact_bitRange
