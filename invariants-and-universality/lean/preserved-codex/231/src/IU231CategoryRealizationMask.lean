import IU231ProductMaps
import IU231CategoryZeroOne
import IUPrimeExtensionRawResampling

/-! Least-Supports.tex L617–620. Restrict a Borel ideal K to the
subsets of a. For a outside K the restricted ideal is meagre.
We use category zero–one and complementation in the mask: a comeagre
ideal would contain two sets covering a. -/

open Set Function MeasureTheory Filter Topology
open scoped Classical Topology
open InvariantsUniversality.PrimeExtension

namespace InvariantsUniversality.Resampling

/-- Reflect meagreness of a Baire set through a continuous dense map
whose inverse images preserve residual sets. -/
theorem meagre_of_dense_pullback {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace Y] {f : X → Y} (hc : Continuous f) (hd : DenseRange f)
    (ht : Tendsto f (residual X) (residual Y)) {A : Set Y}
    (m : BaireMeasurableSet A) (h : IsMeagre (f ⁻¹' A)) : IsMeagre A := by
  obtain ⟨U,oU,e⟩ := m.residualEq_isOpen
  have empty : ¬ U.Nonempty := by
    intro hU
    obtain ⟨_,hu,x,rfl⟩ := (show Dense (range f) from hd).inter_open_nonempty _ oU hU
    have good : ∀ᶠ x in residual X, f x ∈ A ↔ f x ∈ U := ht.eventually e.mem_iff
    have bad : ∀ᶠ x in residual X, f x ∉ A := h
    obtain ⟨z,hz,iffz,hz'⟩ := (dense_of_mem_residual (good.and bad)).inter_open_nonempty _
      (oU.preimage hc) ⟨x,hu⟩
    exact hz' (iffz.mpr hz)
  exact e.mem_iff.mono fun x hx h' => empty ⟨x,hx.mp h'⟩

theorem masked_codes_meagre (K : BitIdeal ℕ) (mk : K.Borel) (fin : K.ContainsFinite)
    {a : Set ℕ} (ha : a ∉ K.sets) :
    IsMeagre {x : Cantor | bitsSupport x ∩ a ∈ K.sets} := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let A := {x : Cantor | bitsSupport x ∩ a ∈ K.sets}
  have mA : MeasurableSet A := by
    let z : Cantor := fun _ => false
    have e : A = (fun x => splice a z x) ⁻¹' K.codes := by
      ext x
      change bitsSupport x ∩ a ∈ K.sets ↔ bitsSupport (splice a z x) ∈ K.sets
      suffices bitsSupport (splice a z x) = bitsSupport x ∩ a by rw [this]
      ext i
      by_cases hi : i ∈ a <;> simp [bitsSupport,splice,z,hi]
    rw [e]
    exact ((measurable_splice a).comp (measurable_const.prodMk measurable_id)) mk
  have step (x y : Cantor) (h : {i | x i ≠ y i}.Finite) (hx : x ∈ A) : y ∈ A := by
    apply K.mono_mem _ (K.union_mem hx (fin _ h))
    rintro i ⟨hi,hA⟩
    by_cases e : x i = y i
    · exact .inl ⟨e.trans hi,hA⟩
    · exact .inr e
  have inv (x y : Cantor) (h : {i | x i ≠ y i}.Finite) : x ∈ A ↔ y ∈ A :=
    ⟨step x y h,step y x (by simpa only [ne_comm] using h)⟩
  by_contra hn
  have full : ∀ᶠ x in residual Cantor, x ∈ A :=
    category_tail_full mA.baireMeasurableSet inv hn
  let t := shiftHomeo (fun _ => true)
  have flip : ∀ᶠ x in residual Cantor, t x ∈ A :=
    (tendsto_residual_of_isOpenMap t.continuous t.isOpenMap).eventually full
  obtain ⟨x,hx,hx'⟩ := (dense_of_mem_residual (full.and flip)).nonempty
  apply ha
  apply K.mono_mem _ (K.union_mem hx hx')
  intro i hi
  change (x i = true ∧ i ∈ a) ∨ (bitShift (fun _ => true) x i = true ∧ i ∈ a)
  cases e : x i <;> simp [bitShift,e,hi]

/-- Exactly the subspace 2^a, padding an input by false off a. -/
noncomputable def maskExtend (a : Set ℕ) (x : a → Bool) : Cantor :=
  fun i => if hi : i ∈ a then x ⟨i,hi⟩ else false

theorem restricted_codes_meagre (K : BitIdeal ℕ) (mk : K.Borel) (fin : K.ContainsFinite)
    {a : Set ℕ} (ha : a ∉ K.sets) : IsMeagre (maskExtend a ⁻¹' K.codes) := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let p := Homeomorph.piEquivPiSubtypeProd (fun i => i ∈ a) (fun _ => Bool)
  let r : Cantor → a → Bool := fun x i => x i.val
  have rc : Continuous r := continuous_fst.comp p.continuous
  have ro : IsOpenMap r := isOpenMap_fst.comp p.isOpenMap
  have rs : Surjective r := by
    intro x
    refine ⟨maskExtend a x,?_⟩
    funext i
    simp [r,maskExtend,i.property]
  have m : Continuous (maskExtend a) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ a
    · simp only [maskExtend,dite_eq_left hi]
      exact continuous_apply _
    · simp only [maskExtend,dite_eq_right hi]
      exact continuous_const
  apply meagre_of_dense_pullback rc rs.denseRange (tendsto_residual_of_isOpenMap rc ro)
    (MeasurableSet.baireMeasurableSet (m.measurable mk))
  have e : r ⁻¹' (maskExtend a ⁻¹' K.codes) = {x : Cantor | bitsSupport x ∩ a ∈ K.sets} := by
    ext x
    change bitsSupport (maskExtend a (r x)) ∈ K.sets ↔ bitsSupport x ∩ a ∈ K.sets
    suffices bitsSupport (maskExtend a (r x)) = bitsSupport x ∩ a by rw [this]
    ext i
    by_cases hi : i ∈ a <;> simp [maskExtend,r,bitsSupport,hi]
  rw [e]
  exact masked_codes_meagre K mk fin ha

#print axioms meagre_of_dense_pullback
#print axioms masked_codes_meagre
#print axioms restricted_codes_meagre

end InvariantsUniversality.Resampling
