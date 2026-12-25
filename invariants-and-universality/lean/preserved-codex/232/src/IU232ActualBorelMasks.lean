import IU232ActualFiniteSupport
import IU231IdealReadings

/-! Least-Supports.tex 693–719. A test by single rows. -/
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Classical
namespace InvariantsUniversality.PrimeExtension.SingleRows
noncomputable section

/-- Apply the fixed Scott theorem only to independent inputs of the same section. -/
private theorem independent_iso (r : Reading) (σ : Action) {F : Tape → StructureTape}
    (m : Measurable F) (sym : Symmetric σ F)
    (single : ∀ n, Invisible (law r) F n) :
    ∀ᶠ p in (law r).two, structureIso (F p.1) (F p.2) := by
  have rank (d : CountableRank) : StructureRankZeroPair F d ∈ (law r).two :=
    (bounded (actualLeastSupport r σ) m sym (by simp only [raw_mix]; exact single) d).2.2
  have common : ∃ z : Tape, MeasurableSet {x | structureIso (F z) (F x)} ∧
      {x | structureIso (F z) (F x)} ∈ (law r).one := by
    cases r
    · exact structureClass_Haar_of_all_bounded_pair_agreements m rank
    · exact structureClass_category_of_all_bounded_pair_agreements m rank
  obtain ⟨z,_,hz⟩ := common
  have good : ∀ᶠ x in (law r).one, structureIso (F z) (F x) := hz
  have snd : ∀ᶠ p in (law r).two, structureIso (F z) (F p.2) := by
    have u (x y : Tape) : mix univ x y = x := by funext i; simp [mix]
    simpa only [u] using (law r).fresh univ good
  exact (((law r).first good).and snd).mono fun _ h =>
    structureIso_equivalence.trans (structureIso_equivalence.symm h.1) h.2

variable {Y : Type*} [MeasurableSpace Y] {f : Rows → Y} {E : Y → Y → Prop}

/-- The event passed back through sections is the Borel pullback of E. -/
private theorem infinite_mask (r : Reading) (σ : Action) {a : Set ℕ} (ha : a.Infinite)
    (hf : Measurable f) (mE : MeasurableSet {p : Y × Y | E p.1 p.2})
    (cls : ∃ c : Y → StructureTape, Measurable c ∧ ∀ u v, E u v ↔ structureIso (c u) (c v))
    (inv : ∀ x y, RowAction σ x y → E (f x) (f y))
    (single : ∀ i ∈ a, ∀ᶠ p in actualPair r, E (f p.1) (f (replace {i} p.1 p.2))) :
    ∀ᶠ p in actualPair r, E (f p.1) (f (replace a p.1 p.2)) := by
  obtain ⟨c,mc,red⟩ := cls
  let g := f ∘ rows
  let F := c ∘ g
  have mg : Measurable g := hf.comp rows.measurable
  have sym : Symmetric σ F := row_symmetry (f := c ∘ f)
    (fun x y h => (red _ _).mp (inv x y h))
  rw [← map_rows_pair r] at single ⊢
  have vis (i) (hi : i ∈ a) : Invisible (law r) F i :=
    row_single (L := law r) (f := c ∘ f) ((single i hi).mono fun _ h => (red _ _).mp h)
  have cf : CanFreeze (law r) := by
    cases r
    · exact haar_canFreeze JPCube.fairHaar JPCube.fairHaar_translate
    · exact category_canFreeze
  let : Infinite a := ha.to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ a) := nonempty_equiv_of_countable
  have each (n : ℕ) : ∀ᶠ x in (law r).one, Invisible (law r) (F ∘ freeze e x) n := by
    have eq : {k | (e k).val ∈ ({(e n).val} : Set ℕ)} = {n} := by
      ext k
      exact (Subtype.val_injective.comp e.injective).eq_iff
    have h := freeze_forward cf e (singleton_subset_iff.mpr (e n).property)
      (P := fun u v => structureIso (F u) (F v)) (vis _ (e n).property)
    rw [eq] at h
    exact h
  have m : MeasurableSet {p : Tape × Tape | E (g p.1) (g p.2)} :=
    mE.preimage ((mg.comp measurable_fst).prodMk (mg.comp measurable_snd))
  have sections : ∀ᶠ x in (law r).one, ∀ᶠ p in (law r).two,
      E (g (freeze e x p.1)) (g (freeze e x p.2)) := by
    refine (eventually_countable_forall.mpr each).mono fun x hx => ?_
    have h := independent_iso r σ (F := F ∘ freeze e x)
      ((mc.comp mg).comp (measurable_freeze e x))
      (fun _ _ step => sym _ _ (section_moves e x step)) hx
    exact h.mono fun _ hp => (red _ _).mpr hp
  have h := unfreeze cf e (P := fun u v => E (g u) (g v)) m sections
  refine eventually_map.mpr (h.mono fun p hp => ?_)
  change E (f (rows p.1)) (f (replace a (rows p.1) (rows p.2)))
  rw [← rows_mix]
  exact hp

variable [StandardBorelSpace Y]

/-- The source ideal contains only the empty mask. -/
private theorem test_ideal (r : Reading) (hf : Measurable f) (eq : Equivalence E)
    (mE : MeasurableSet {p : Y × Y | E p.1 p.2}) :
    ∃ K : BitIdeal ℕ, K.sets = Resampling.J (X := fun _ => Tape) (actualPair r) f E ∧
      (K.sets = univ ↔ Resampling.OneClass (X := fun _ => Tape) (actualOne r) f E) := by
  let I : BitIdeal ℕ := ⟨{s | s ⊆ ∅},Subset.rfl,fun h k => h.trans k,
    fun h k => union_subset h k⟩
  have obs : Resampling.Observes (X := fun _ => Tape) I f E := by
    intro x y h
    change {i | x i ≠ y i} ⊆ ∅ at h
    have he : x = y := funext fun i => by_contra fun ne => h (a := i) ne
    rw [he]
    exact eq.refl _
  cases r
  · obtain ⟨K,h,_,one⟩ := Resampling.probability_ideal
      (fun _ : ℕ => RowPermutation.rowLaw) hf.nullMeasurable obs eq mE
    exact ⟨K,h,one⟩
  · let := upgradeStandardBorel Y
    let : PolishSpace Bool :=
      ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
        (show Injective Bool.toNat by decide)).polishSpace
    let : PolishSpace Tape := PolishSpace.mk
    have b : Resampling.BaireMap f := fun _ o => (hf o.measurableSet).baireMeasurableSet
    obtain ⟨K,h,_,one⟩ := Resampling.category_ideal b obs eq mE
    exact ⟨K,h,one⟩

private theorem finite_mask (K : BitIdeal ℕ) {a : Set ℕ} (ha : a.Finite)
    (h : ∀ i ∈ a, {i} ∈ K.sets) : a ∈ K.sets := by
  induction a, ha using Set.Finite.induction_on with
  | empty => exact K.empty_mem
  | @insert i s _ _ ih =>
    rw [← singleton_union]
    exact K.union_mem (h i (mem_insert i s)) (ih fun j hj => h j (mem_insert_of_mem i hj))

/-- Theorem 2.3.2, for each mask separately. -/
theorem single_rows (r : Reading) (σ : Action) (a : Set ℕ)
    (hf : Measurable f) (eq : Equivalence E)
    (mE : MeasurableSet {p : Y × Y | E p.1 p.2})
    (cls : ∃ c : Y → StructureTape, Measurable c ∧ ∀ u v, E u v ↔ structureIso (c u) (c v))
    (inv : ∀ x y, RowAction σ x y → E (f x) (f y)) :
    (∀ᶠ p in actualPair r, E (f p.1) (f (replace a p.1 p.2))) ↔
    (∀ i ∈ a, ∀ᶠ p in actualPair r, E (f p.1) (f (replace {i} p.1 p.2))) := by
  obtain ⟨K,hK,_⟩ := test_ideal r hf eq mE
  have mem (s : Set ℕ) : s ∈ K.sets ↔
      ∀ᶠ p in actualPair r, E (f p.1) (f (replace s p.1 p.2)) := by
    rw [hK]
    rfl
  constructor
  · intro h i hi
    exact (mem _).mp (K.mono_mem (singleton_subset_iff.mpr hi) ((mem a).mpr h))
  · intro h
    rcases a.finite_or_infinite with ha | ha
    · exact (mem a).mp (finite_mask K ha fun i hi => (mem _).mpr (h i hi))
    · exact infinite_mask r σ ha hf mE cls inv h

theorem resampling_ideal (r : Reading) (σ : Action)
    (hf : Measurable f) (eq : Equivalence E)
    (mE : MeasurableSet {p : Y × Y | E p.1 p.2})
    (cls : ∃ c : Y → StructureTape, Measurable c ∧ ∀ u v, E u v ↔ structureIso (c u) (c v))
    (inv : ∀ x y, RowAction σ x y → E (f x) (f y)) :
    Resampling.J (X := fun _ => Tape) (actualPair r) f E =
      𝒫 {i | ∀ᶠ p in actualPair r, E (f p.1) (f (replace {i} p.1 p.2))} := by
  ext a
  exact single_rows r σ a hf eq mE cls inv

/-- Expanded BorelStep with literal tape isomorphism, row law and splice. -/
theorem expandedBorelStep (r : Reading) (σ : Action) (a : Set ℕ)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (f : Rows → Y) (E : Y → Y → Prop)
    (hf : Measurable f) (eq : Equivalence E)
    (mE : MeasurableSet {p : Y × Y | E p.1 p.2})
    (cls : ∃ c : Y → StructureTape, Measurable c ∧ ∀ u v, E u v ↔
      ∃ e : ℕ ≃ ℕ, ∀ n i (t : Fin n → ℕ), c u ⟨n,i,t⟩ = c v ⟨n,i,e ∘ t⟩)
    (inv : ∀ x y, RowAction σ x y → E (f x) (f y)) :
    let bit := bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩
    let fair := Measure.infinitePi fun _ : ℕ => bit
    let ν := Measure.infinitePi fun _ : ℕ => fair
    let L : Filter (Rows × Rows) := match r with
      | .probability => ae (ν.prod ν)
      | .category => residual (Rows × Rows)
    (∀ i ∈ a, ∀ᶠ p in L, E (f p.1) (f fun j => if j ∈ ({i} : Set ℕ) then p.2 j else p.1 j)) →
    ∀ᶠ p in L, E (f p.1) (f fun j => if j ∈ a then p.2 j else p.1 j) := by
  have h := (single_rows r σ a hf eq mE cls inv).mpr
  have one (i : ℕ) (x y : Rows) : replace {i} x y =
      fun j => if j ∈ ({i} : Set ℕ) then y j else x j := by
    funext j
    by_cases hj : j = i <;> simp [replace,hj]
  simp only [one] at h
  cases r <;> exact h

end
#print axioms single_rows
#print axioms resampling_ideal
#print axioms expandedBorelStep
end InvariantsUniversality.PrimeExtension.SingleRows
