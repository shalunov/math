import IUGregoryActualRawFirstJumpComparability

universe i x
namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section

variable {I : Type i} [LinearOrder I] {X : Type x}

/-- Two presentations agree on a layer exactly when both inclusions hold. -/
def hostLayerAgreement (R : I → X → X → Prop) (j : I) (x y : X) : Prop :=
  R j x y ∧ R j y x

/-- One symmetric color for the entire host, with value false on its diagonal. -/
def hostFirstComparable (R : I → X → X → Prop) (x y : X) : Prop :=
  ∃ j, (∀ k, k < j → hostLayerAgreement R k x y) ∧
    ¬hostLayerAgreement R j x y ∧ (R j x y ∨ R j y x)

theorem hostFirstComparable_symm (R : I → X → X → Prop) (x y : X) :
    hostFirstComparable R x y ↔ hostFirstComparable R y x := by
  have swap (x y : X) (h : hostFirstComparable R x y) : hostFirstComparable R y x := by
    obtain ⟨j, lo, ne, co⟩ := h
    exact ⟨j, fun k hk => (lo k hk).symm, fun he => ne he.symm, co.symm⟩
  exact ⟨swap x y, swap y x⟩

theorem hostFirstComparable_invariant (E : Setoid X) (R : I → X → X → Prop)
    (trans : ∀ j x y z, R j x y → R j y z → R j x z)
    (classifies : ∀ x y, E.r x y ↔ ∀ j, R j x y ∧ R j y x)
    (x x' y y' : X) (hx : E.r x x') (hy : E.r y y') :
    hostFirstComparable R x y ↔ hostFirstComparable R x' y' := by
  have inv (j : I) {a a' b b' : X} (h : E.r a a') (k : E.r b b') :
      R j a b ↔ R j a' b' := by
    obtain ⟨h₁, h₂⟩ := (classifies _ _).mp h j
    obtain ⟨k₁, k₂⟩ := (classifies _ _).mp k j
    exact ⟨fun H => trans j _ _ _ h₂ (trans j _ _ _ H k₁),
      fun H => trans j _ _ _ h₁ (trans j _ _ _ H k₂)⟩
  simp only [hostFirstComparable, hostLayerAgreement, inv _ hx hy, inv _ hy hx]

/-- On any fixed lower fiber, a disagreement now is necessarily the first. -/
theorem hostFirstComparable_at (R : I → X → X → Prop) (j : I) {x y : X}
    (lo : ∀ k, k < j → hostLayerAgreement R k x y)
    (ne : ¬hostLayerAgreement R j x y) :
    hostFirstComparable R x y ↔ (R j x y ∨ R j y x) := by
  refine ⟨?_, fun co => ⟨j, lo, ne, co⟩⟩
  rintro ⟨k, low, diff, co⟩
  rcases lt_trichotomy k j with h | rfl | h
  · exact (diff (lo k h)).elim
  · exact co
  · exact (ne (low j h)).elim

section Measurability
variable [MeasurableSpace X] (R : I → X → X → Prop)
  (mR : ∀ j, MeasurableSet {p : X × X | R j p.1 p.2})
include mR

omit [LinearOrder I] in
theorem hostLayerAgreement_borel (j : I) :
    MeasurableSet {p : X × X | hostLayerAgreement R j p.1 p.2} :=
  (mR j).inter ((mR j).preimage measurable_swap)

theorem hostFirstComparable_borel [Countable I] :
    MeasurableSet {p : X × X | hostFirstComparable R p.1 p.2} := by
  have eq : {p : X × X | hostFirstComparable R p.1 p.2} =
      ⋃ j, (⋂ k : Iio j, {p : X × X | hostLayerAgreement R k.val p.1 p.2}) ∩
        ({p : X × X | hostLayerAgreement R j p.1 p.2}ᶜ ∩
          ({p : X × X | R j p.1 p.2} ∪ {p : X × X | R j p.2 p.1})) := by
    ext p
    simp [hostFirstComparable]
  rw [eq]
  exact MeasurableSet.iUnion fun j =>
    (MeasurableSet.iInter fun k : Iio j => hostLayerAgreement_borel R mR k.val).inter
      ((hostLayerAgreement_borel R mR j).compl.inter
        ((mR j).union ((mR j).preimage measurable_swap)))

omit [LinearOrder I] in
theorem hostLayerClassification_borel [Countable I] (E : Setoid X)
    (classifies : ∀ x y, E.r x y ↔ ∀ j, R j x y ∧ R j y x) :
    MeasurableSet {p : X × X | E.r p.1 p.2} := by
  have eq : {p : X × X | E.r p.1 p.2} =
      ⋂ j, {p : X × X | hostLayerAgreement R j p.1 p.2} := by
    ext p
    rw [mem_iInter]
    exact classifies p.1 p.2
  rw [eq]
  exact MeasurableSet.iInter (hostLayerAgreement_borel R mR)

end Measurability

/-- A homogeneous restriction of the host gives an antichain or a chain
of actual enumerated sets when all lower layers agree. -/
theorem hostFirstComparable_rosters (E : Setoid X) (R : I → X → X → Prop)
    (classifies : ∀ x y, E.r x y ↔ ∀ j, R j x y ∧ R j y x)
    {H : Set X} (hom : HomogeneousOn E.r (hostFirstComparable R) H)
    (j : I) (K : Set ValueList) (back : ValueList → X) (F : BorelReadBank)
    (inside : ∀ z ∈ K, back z ∈ H)
    (lo : ∀ z ∈ K, ∀ w ∈ K, ∀ k, k < j → hostLayerAgreement R k (back z) (back w))
    (incl : ∀ z ∈ K, ∀ w ∈ K, R j (back z) (back w) ↔ range (F.read z) ⊆ range (F.read w)) :
    (∀ z ∈ K, ∀ w ∈ K, ¬(range (F.read z) ⊂ range (F.read w))) ∨
      (∀ z ∈ K, ∀ w ∈ K, range (F.read z) ⊆ range (F.read w) ∨
        range (F.read w) ⊆ range (F.read z)) := by
  rcases hom with anti | chain
  · left
    intro z hz w hw strict
    have diff : ¬hostLayerAgreement R j (back z) (back w) :=
      fun h => strict.2 ((incl w hw z hz).mp h.2)
    exact anti _ (inside z hz) _ (inside w hw) (fun h => diff ((classifies _ _).mp h j))
      ⟨j, lo z hz w hw, diff, Or.inl ((incl z hz w hw).mpr strict.1)⟩
  · right
    intro z hz w hw
    by_cases eq : hostLayerAgreement R j (back z) (back w)
    · exact Or.inl ((incl z hz w hw).mp eq.1)
    have col := chain _ (inside z hz) _ (inside w hw)
      (fun h => eq ((classifies _ _).mp h j))
    exact ((hostFirstComparable_at R j (lo z hz w hw) eq).mp col).imp
      (incl z hz w hw).mp (incl w hw z hz).mp

end
end InvariantsUniversality.HomogeneousHost
