import IUPrimeExtensionLiteralFixedScottTypicality492

/-! Least-Supports, single rows. Once the lower layers have a common
reference tape, membership among its extension types is a real code.
Off that set the same Borel formula still gives an isomorphism-invariant
list. Only the readback uses the lower-layer tests. -/

open Set Function Filter MeasureTheory Ordinal MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

noncomputable section

def tupleTypesIncluded (b : Ordinal.{0}) (M R : StructureTape) : Prop :=
  ∀ (k : ℕ) (u : NatTuple k), ∃ v, backForth b M u R v

theorem tupleTypesIncluded.trans {b : Ordinal.{0}} {M N R : StructureTape}
    (h : tupleTypesIncluded b M N) (g : tupleTypesIncluded b N R) :
    tupleTypesIncluded b M R := by
  intro k u
  obtain ⟨v,hv⟩ := h k u
  obtain ⟨w,hw⟩ := g k v
  exact ⟨w,backForth_trans b hv hw⟩

private abbrev RelativeTypeBits (a : CountableRank) (k : ℕ) :=
  ((Fin k × Fin k) → Bool) × ((Σ n : ℕ, ℕ × (Fin n → Fin k)) → Bool) ×
    ((Iio a.val × NatTuple (k+1)) → Bool)

private def relativeType (a : CountableRank) (R : StructureTape) {k : ℕ}
    (u : NatTuple k) (M : StructureTape) : RelativeTypeBits a k :=
  (fun p => decide (u p.1 = u p.2), fun p => M ⟨p.1,p.2.1,u ∘ p.2.2⟩,
    fun p => decide (∃ x, backForth p.1.val M (appendNat u x) R p.2))

private theorem measurable_relativeType (a : CountableRank) (R : StructureTape)
    {k : ℕ} (u : NatTuple k) : Measurable (relativeType a R u) := by
  refine measurable_const.prodMk ((measurable_pi_iff.2 fun p =>
    measurable_pi_apply (⟨p.1,p.2.1,u ∘ p.2.2⟩ : RelationalCoordinate)).prodMk ?_)
  apply measurable_pi_iff.mpr
  intro p
  have h : Measurable (fun M : StructureTape =>
      ∃ x, backForth p.1.val M (appendNat u x) R p.2) :=
    Measurable.exists fun x => measurableSet_setOfPred.mp
      ((backForth_borel p.1.val (p.1.property.trans a.property) (appendNat u x) p.2).preimage
        (measurable_id.prodMk measurable_const))
  exact (measurable_of_countable (fun q : Prop => decide q)).comp h

private theorem relativeType_of_backForth (a : CountableRank) (R : StructureTape)
    {M N : StructureTape} {k : ℕ} {u v : NatTuple k} (h : backForth a.val M u N v) :
    relativeType a R u M = relativeType a R v N := by
  rw [backForth] at h
  apply Prod.ext
  · exact funext (fun p => decide_eq_decide.mpr (h.1.1 p.1 p.2))
  apply Prod.ext
  · exact funext (fun p => h.1.2 p.1 p.2.1 p.2.2)
  apply funext
  rintro ⟨b,w⟩
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := (h.2 b.val b.property).1 x
    exact ⟨y,backForth_trans b.val (backForth_symm b.val hy) hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := (h.2 b.val b.property).2 y
    exact ⟨x,backForth_trans b.val hx hy⟩

private theorem backForth_of_relativeType (a : CountableRank) (R : StructureTape)
    {M N : StructureTape} {k : ℕ} {u v : NatTuple k}
    (hM : ∀ b : Iio a.val, tupleTypesIncluded b.val M R)
    (hN : ∀ b : Iio a.val, tupleTypesIncluded b.val N R)
    (h : relativeType a R u M = relativeType a R v N) : backForth a.val M u N v := by
  rw [backForth]
  refine ⟨⟨fun i j => decide_eq_decide.mp (congrFun (congrArg Prod.fst h) (i,j)),
    fun n i s => congrFun (congrArg (fun t => t.2.1) h) ⟨n,i,s⟩⟩, ?_⟩
  intro b hb
  have ext (w : NatTuple (k+1)) :
      (∃ x, backForth b M (appendNat u x) R w) ↔ (∃ y, backForth b N (appendNat v y) R w) :=
    decide_eq_decide.mp (congrFun (congrArg (fun t => t.2.2) h) (⟨b,hb⟩,w))
  constructor
  · intro x
    obtain ⟨w,hw⟩ := hM ⟨b,hb⟩ _ (appendNat u x)
    obtain ⟨y,hy⟩ := (ext w).mp ⟨x,hw⟩
    exact ⟨y,backForth_trans b hw (backForth_symm b hy)⟩
  · intro y
    obtain ⟨w,hw⟩ := hN ⟨b,hb⟩ _ (appendNat v y)
    obtain ⟨x,hx⟩ := (ext w).mpr ⟨y,hw⟩
    exact ⟨x,backForth_trans b hx (backForth_symm b hw)⟩

/-- For each arity, enumerate a Borel list of codes of precisely the
tuple profiles. Full type equality can be read on the common lower layers. -/
theorem relative_tuple_list (a : CountableRank) (R : StructureTape) (k : ℕ) :
    ∃ g : ℕ → StructureTape → Cantor, (∀ i, Measurable (g i)) ∧
      (∀ M N, structureIso M N → range (fun i => g i M) = range (fun i => g i N)) ∧
      ∀ M N, (∀ b : Iio a.val, tupleTypesIncluded b.val M R) →
        (∀ b : Iio a.val, tupleTypesIncluded b.val N R) →
        range (fun i => g i M) = range (fun i => g i N) →
        ∀ u : NatTuple k, ∃ v, backForth a.val M u N v := by
  let : Countable (Iio a.val) := (Cardinal.countable_Iio_of_lt_omega_one a.property).to_subtype
  obtain ⟨c,mc,hc⟩ := measurable_injection_nat_bool_of_countablySeparated (RelativeTypeBits a k)
  obtain ⟨e,he⟩ := exists_surjective_nat (NatTuple k)
  let g (i : ℕ) := c ∘ relativeType a R (e i)
  have sub (M N : StructureTape) (h : structureIso M N) :
      range (fun i => g i M) ⊆ range (fun i => g i N) := by
    obtain ⟨p,hp⟩ := h
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := he (p ∘ e i)
    refine ⟨j, ?_⟩
    change c (relativeType a R (e j) N) = c (relativeType a R (e i) M)
    rw [hj, relativeType_of_backForth a R (backForth_iso a.val p hp (e i))]
  refine ⟨g, fun i => mc.comp (measurable_relativeType a R (e i)),
    fun M N h => Subset.antisymm (sub M N h) (sub N M (structureIso_equivalence.symm h)), ?_⟩
  intro M N hM hN h u
  obtain ⟨i,rfl⟩ := he u
  obtain ⟨j,hj⟩ := (show g i M ∈ range (fun j => g j N) from by rw [← h]; exact ⟨i,rfl⟩)
  exact ⟨e j,backForth_of_relativeType a R hM hN (hc hj.symm)⟩

end
#print axioms tupleTypesIncluded.trans
#print axioms relative_tuple_list
end InvariantsUniversality.PrimeExtension
