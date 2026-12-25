import IUPrimeExtensionBorelRanks

/-! Least-Supports.tex, 532–537 and 601–606. The four pointclasses
and the transfer from positive additive sections to full sections.
The zero-one input concerns the final comparison only. -/

open Set Function Filter MeasureTheory Ordinal
open scoped Classical
open InvariantsUniversality.PrimeExtension

namespace InvariantsUniversality.Resampling

noncomputable section

universe u v

/-- The remainder after ordinal division by ω is a finite ordinal. -/
def finiteTail (ξ : Ordinal.{0}) : ℕ :=
  Classical.choose (lt_omega0.mp (Ordinal.mod_lt ξ omega0_ne_zero))

theorem finiteTail_spec (ξ : Ordinal.{0}) : ξ % ω = (finiteTail ξ : Ordinal.{0}) :=
  Classical.choose_spec (lt_omega0.mp (Ordinal.mod_lt ξ omega0_ne_zero))

theorem finiteTail_decomposition (ξ : Ordinal.{0}) :
    ω * (ξ / ω) + (finiteTail ξ : Ordinal.{0}) = ξ := by
  rw [← finiteTail_spec]
  exact Ordinal.div_add_mod ξ ω

/-- The two difference constructors carry the printed positive countable length. -/
inductive RankClass where
  | sigma
  | pi
  | diff (η : Ordinal.{0}) (pos : 1 ≤ η) (cnt : η < ω₁)
  | dual (η : Ordinal.{0}) (pos : 1 ≤ η) (cnt : η < ω₁)

variable {X : Type u} {Y : Type v} {η α : Ordinal.{0}}

def FirstEntry (U : Iio η → Set Y) (i : Iio η) (y : Y) : Prop :=
  y ∈ U i ∧ ∀ j, j < i → y ∉ U j

/-- The missing-entry case is rejected, including at limit lengths. -/
def differenceSet (U : Iio η → Set Y) : Set Y :=
  {y | ∃ i, FirstEntry U i y ∧ finiteTail i.val % 2 ≠ finiteTail η % 2}

theorem FirstEntry.unique {U : Iio η → Set Y} {i j : Iio η} {y : Y}
    (hi : FirstEntry U i y) (hj : FirstEntry U j y) : i = j :=
  le_antisymm (le_of_not_gt fun h => hi.2 j h hj.1) (le_of_not_gt fun h => hj.2 i h hi.1)

variable [TopologicalSpace Y]

/-- An increasing η-sequence of additive sets, evaluated at its first entry. -/
def DifferenceRank (α η : Ordinal.{0}) (B : Set Y) : Prop :=
  ∃ U : Iio η → Set Y, Monotone U ∧ (∀ i, PrimeSigma α (U i)) ∧ B = differenceSet U

def HasRank (Γ : RankClass) (α : Ordinal.{0}) (B : Set Y) : Prop :=
  match Γ with
  | .sigma => PrimeSigma α B
  | .pi => PrimePi α B
  | .diff η _ _ => DifferenceRank α η B
  | .dual η _ _ => DifferenceRank α η Bᶜ

theorem DifferenceRank.preimage [TopologicalSpace X] {B : Set Y}
    (h : DifferenceRank α η B) {f : X → Y} (hf : Continuous f) :
    DifferenceRank α η (f ⁻¹' B) := by
  obtain ⟨U,mono,rk,rfl⟩ := h
  exact ⟨fun i => f ⁻¹' U i,fun _ _ hij => preimage_mono (mono hij),
    fun i => (rk i).preimage hf,rfl⟩

theorem HasRank.preimage [TopologicalSpace X] {Γ : RankClass} {B : Set Y}
    (h : HasRank Γ α B) {f : X → Y} (hf : Continuous f) :
    HasRank Γ α (f ⁻¹' B) := by
  cases Γ with
  | sigma => exact PrimeSigma.preimage h hf
  | pi => exact PrimePi.preimage h hf
  | diff η _ _ => exact DifferenceRank.preimage h hf
  | dual η _ _ => exact DifferenceRank.preimage (B := Bᶜ) h hf

theorem DifferenceRank.measurableSet [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {B : Set Y} (h : DifferenceRank α η B) (cnt : η < ω₁) : MeasurableSet B := by
  let : Countable (Iio η) := (Cardinal.countable_Iio_of_lt_omega_one cnt).to_subtype
  obtain ⟨U,_,rk,rfl⟩ := h
  have eq : differenceSet U =
      ⋃ (i : Iio η) (_ : finiteTail i.val % 2 ≠ finiteTail η % 2),
        (U i ∩ ⋂ (j : Iio η) (_ : j < i), (U j)ᶜ) := by
    ext y
    simp only [differenceSet, FirstEntry, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      mem_iInter, mem_compl_iff, exists_prop]
    exact exists_congr fun _ => and_comm
  rw [eq]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (rk i).measurableSet.inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (rk j).measurableSet.compl)

theorem HasRank.measurableSet [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Γ : RankClass} {B : Set Y} (h : HasRank Γ α B) : MeasurableSet B := by
  cases Γ with
  | sigma => exact PrimeSigma.measurableSet h
  | pi => exact PrimePi.measurableSet h
  | diff η _ cnt => exact DifferenceRank.measurableSet h cnt
  | dual η _ cnt => exact (DifferenceRank.measurableSet (B := Bᶜ) h cnt).of_compl

variable (L : Filter X) [L.NeBot] [CountableInterFilter L] (b : Cantor → X → Y)

omit [TopologicalSpace Y] [L.NeBot] in
/-- The first nonnegligible section still has nonnegligible mass after
removing every earlier section. This uses no zero-one law for the U i. -/
theorem frequent_first_entry (cnt : η < ω₁) (U : Iio η → Set Y) (i : Iio η) (a : Cantor)
    (hi : FirstEntry (fun j => {c | ∃ᶠ x in L, b c x ∈ U j}) i a) :
    ∃ᶠ x in L, FirstEntry U i (b a x) := by
  let : Countable (Iio η) := (Cardinal.countable_Iio_of_lt_omega_one cnt).to_subtype
  have avoid : ∀ᶠ x in L, ∀ j, j < i → b a x ∉ U j := by
    apply eventually_countable_forall.mpr
    intro j
    by_cases hj : j < i
    · exact (not_frequently.mp (hi.2 j hj)).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ e => (hj e).elim
  exact Frequently.and_eventually hi.1 avoid

omit [TopologicalSpace Y] in
/-- Replace each additive test by its positive-section parameters.
Only the accepted difference as a whole is assumed zero-one. -/
theorem full_difference_eq (cnt : η < ω₁) (U : Iio η → Set Y)
    (h01 : ∀ a, (∀ᶠ x in L, b a x ∈ differenceSet U) ∨ ∀ᶠ x in L, b a x ∉ differenceSet U) :
    {a | ∀ᶠ x in L, b a x ∈ differenceSet U} =
      differenceSet (fun i => {a | ∃ᶠ x in L, b a x ∈ U i}) := by
  let : Countable (Iio η) := (Cardinal.countable_Iio_of_lt_omega_one cnt).to_subtype
  let V (i : Iio η) := {a | ∃ᶠ x in L, b a x ∈ U i}
  ext a
  change (∀ᶠ x in L, b a x ∈ differenceSet U) ↔ a ∈ differenceSet V
  constructor
  · intro h
    have hit : {i | a ∈ V i}.Nonempty := by
      by_contra none
      have avoid : ∀ᶠ x in L, ∀ i, b a x ∉ U i :=
        eventually_countable_forall.mpr fun i => not_frequently.mp fun hv => none ⟨i,hv⟩
      obtain ⟨x,⟨i,hi,_⟩,hx⟩ := (h.and avoid).exists
      exact hx i hi.1
    obtain ⟨i,hi,minimal⟩ := wellFounded_lt.has_min _ hit
    have e : FirstEntry V i a := ⟨hi,fun j hj hmem => minimal j hmem hj⟩
    obtain ⟨x,hx,j,hj,parity⟩ := ((frequent_first_entry L b cnt U i a e).and_eventually h).exists
    exact ⟨i,e,(hx.unique hj).symm ▸ parity⟩
  · rintro ⟨i,hi,parity⟩
    have freq : ∃ᶠ x in L, b a x ∈ differenceSet U :=
      (frequent_first_entry L b cnt U i a hi).mono fun _ hx => ⟨i,hx,parity⟩
    exact (h01 a).resolve_right freq

theorem DifferenceRank.full_sections {B : Set Y} (hB : DifferenceRank α η B) (cnt : η < ω₁)
    (hpos : ∀ C : Set Y, PrimeSigma α C → PrimeSigma α {a | ∃ᶠ x in L, b a x ∈ C})
    (h01 : ∀ a, (∀ᶠ x in L, b a x ∈ B) ∨ ∀ᶠ x in L, b a x ∉ B) :
    DifferenceRank α η {a | ∀ᶠ x in L, b a x ∈ B} := by
  obtain ⟨U,mono,rk,rfl⟩ := hB
  exact ⟨fun i => {a | ∃ᶠ x in L, b a x ∈ U i},
    fun _ _ hij _ h => Frequently.mono h (fun _ hx => mono hij hx),
    fun i => hpos _ (rk i),full_difference_eq L b cnt U h01⟩

omit [TopologicalSpace Y] [CountableInterFilter L] in
/-- Complementation of the *final* test exchanges its two full-section
sets when every final section is negligible or full. -/
theorem full_compl_eq {B : Set Y}
    (h01 : ∀ a, (∀ᶠ x in L, b a x ∈ B) ∨ ∀ᶠ x in L, b a x ∉ B) :
    {a | ∀ᶠ x in L, b a x ∈ Bᶜ} = {a | ∀ᶠ x in L, b a x ∈ B}ᶜ := by
  ext a
  exact ⟨fun hn h => Eventually.frequently h hn,(h01 a).resolve_left⟩

/-- The original rank transfer at every printed α, simultaneously for
additive, multiplicative, difference and dual difference tests. -/
theorem rank_of_zero_one_sections {Γ : RankClass} {α : Ordinal.{0}} {B : Set Y}
    (hB : HasRank Γ α B)
    (hpos : ∀ C : Set Y, PrimeSigma α C → PrimeSigma α {a | ∃ᶠ x in L, b a x ∈ C})
    (h01 : ∀ a, (∀ᶠ x in L, b a x ∈ B) ∨ ∀ᶠ x in L, b a x ∉ B) :
    HasRank Γ α {a | ∀ᶠ x in L, b a x ∈ B} := by
  cases Γ with
  | sigma =>
    have he : {a | ∀ᶠ x in L, b a x ∈ B} = {a | ∃ᶠ x in L, b a x ∈ B} := by
      ext a
      exact ⟨Eventually.frequently,fun hf => (h01 a).resolve_right hf⟩
    rw [he]
    exact hpos B hB
  | pi =>
    have he : {a | ∀ᶠ x in L, b a x ∈ B}ᶜ = {a | ∃ᶠ x in L, b a x ∈ Bᶜ} := by
      ext a
      exact not_eventually
    change PrimeSigma α {a | ∀ᶠ x in L, b a x ∈ B}ᶜ
    rw [he]
    exact hpos Bᶜ hB
  | diff η _ cnt => exact DifferenceRank.full_sections L b hB cnt hpos h01
  | dual η _ cnt =>
    change DifferenceRank α η {a | ∀ᶠ x in L, b a x ∈ B}ᶜ
    rw [← full_compl_eq L b h01]
    apply DifferenceRank.full_sections L b (B := Bᶜ) hB cnt hpos
    intro a
    exact (h01 a).symm.imp_right fun yes => yes.mono fun _ hx hno => hno hx

end

#check rank_of_zero_one_sections
#print axioms finiteTail_decomposition
#print axioms HasRank.measurableSet
#print axioms HasRank.preimage
#print axioms frequent_first_entry
#print axioms full_difference_eq
#print axioms DifferenceRank.full_sections
#print axioms rank_of_zero_one_sections

end InvariantsUniversality.Resampling
