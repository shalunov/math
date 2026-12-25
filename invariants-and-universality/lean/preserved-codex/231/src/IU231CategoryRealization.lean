import IU231CategoryRealizationMask
import IUPrimeExtensionColumns
import Mathlib.Topology.DenseEmbedding

/-! The category realization in Least-Supports.tex L545–555,610–622.
Labels are continuous on dense open subspaces. The two-sided labels
read every bit there, so the disagreement map is continuous, open
and onto. The actual test is evaluated on the original product. -/

open Set Function Filter MeasureTheory Topology
open scoped Classical Topology
open InvariantsUniversality.PrimeExtension

namespace InvariantsUniversality.Resampling

theorem category_bit_label (Y : Type*) [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nontrivial Y] :
    ∃ c : Y → Bool, Measurable c ∧ ∃ G : Set Y, IsOpen G ∧ Dense G ∧
      IsOpenQuotientMap (fun x : G => c x.val) := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Y
  obtain ⟨U,V,oU,oV,hx,hy,dis⟩ := t2_separation hxy
  let c : Y → Bool := fun z => decide (z ∈ U)
  have mc : Measurable c := measurable_bit_code (P := fun z => z ∈ U) oU.measurableSet
  let G := coborder U
  have ey : y ∉ closure U := fun h => Set.disjoint_left.mp (dis.closure_left oV) h hy
  have yg : y ∈ G := mem_coborder_iff_imp.mpr (fun h => (ey h).elim)
  have xg : x ∈ G := subset_coborder hx
  let f : G → Bool := fun z => c z.val
  have sur : Surjective f := by
    rintro (_|_)
    · exact ⟨⟨y,yg⟩,by simp [f,c,show y ∉ U from fun h => ey (subset_closure h)]⟩
    · exact ⟨⟨x,xg⟩,by simp [f,c,hx]⟩
  have hc : Continuous f := by
    rw [continuous_bool_rng true]
    have e : f ⁻¹' {true} = (fun z : G => z.val) ⁻¹' U := by
      ext z
      simp [f,c]
    have h : (fun z : G => z.val) ⁻¹' U = (fun z : G => z.val) ⁻¹' closure U := by
      ext z
      exact ⟨fun h => subset_closure h,mem_coborder_iff_imp.mp z.property⟩
    rw [e]
    refine ⟨?_,oU.preimage continuous_subtype_val⟩
    rw [h]
    exact isClosed_closure.preimage continuous_subtype_val
  exact ⟨c,mc,G,oU.isLocallyClosed.isOpen_coborder,dense_coborder,
    sur,hc,fun _ _ => isOpen_discrete _⟩

private theorem pull_dense_inducing {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    {g : W → Z} (h : IsDenseInducing g) : Tendsto g (residual W) (residual Z) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro U ⟨o,d⟩
  apply residual_of_dense_open (o.preimage h.continuous)
  apply h.dense_image.mp
  intro x
  exact closure_minimal (h.dense.subset_closure_image_preimage_of_isOpen o)
    isClosed_closure (d x)

variable {X : ℕ → Type*}

/-- On products of continuity subspaces, coordinatewise disagreement
is open onto the whole Cantor space. Restriction to a mask retains
just the bits of interest. -/
theorem open_label_disagreements [∀ i, TopologicalSpace (X i)]
    (c : ∀ i, X i → Bool) (h : ∀ i, IsOpenQuotientMap (c i)) :
    IsOpenQuotientMap (fun p : Pair X => bitShift (fun i => c i (p.2 i))
      (fun i => c i (p.1 i))) := by
  have g : IsOpenQuotientMap (fun p : CantorPair => bitShift p.2 p.1) :=
    ⟨fun z => ⟨(z,fun _ => false),bitShift_zero z⟩,
      continuous_fst.comp rawShear.continuous,isOpenMap_fst.comp rawShear.isOpenMap⟩
  have f := IsOpenQuotientMap.piMap h
  exact g.comp (f.prodMap f)

private theorem label_diff (c : ∀ i, X i → Bool) (a : Set ℕ) (p : Pair X) :
    bitsDiff (fun i => c i (p.1 i)) (fun i => c i (splice a p.1 p.2 i)) =
      bitsSupport (bitShift (fun i => c i (p.2 i)) (fun i => c i (p.1 i))) ∩ a := by
  ext i
  by_cases hi : i ∈ a
  · cases h : c i (p.1 i) <;> cases k : c i (p.2 i) <;>
      simp [bitsDiff,bitsSupport,splice,hi,bitShift,h,k]
  · simp [bitsDiff,splice,hi]

variable [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

/-- Failure is generic on the original pair space for every outside mask. -/
theorem category_label_failure (K : BitIdeal ℕ) (mk : K.Borel) (fin : K.ContainsFinite)
    (c : ∀ i, X i → Bool) (mc : ∀ i, Measurable (c i))
    (G : ∀ i, Set (X i)) (o : ∀ i, IsOpen (G i)) (d : ∀ i, Dense (G i))
    (q : ∀ i, IsOpenQuotientMap (fun x : G i => c i x.val))
    {a : Set ℕ} (ha : a ∉ K.sets) :
    IsMeagre {p : Pair X | bitsDiff (fun i => c i (p.1 i))
      (fun i => c i (splice a p.1 p.2 i)) ∈ K.sets} := by
  let : ∀ i, PolishSpace (G i) := fun i => (o i).polishSpace
  let g : Bank (fun i => ↥(G i)) → Bank X := fun x i => (x i).val
  have dg : IsDenseInducing g :=
    ⟨IsInducing.piMap (fun i => (d i).isDenseInducing_val.isInducing),
      DenseRange.piMap (fun i => (d i).denseRange_val)⟩
  have h := dg.prodMap dg
  have m : Measurable (fun x : Bank X => fun i => c i (x i)) :=
    measurable_pi_iff.mpr fun i => (mc i).comp (measurable_pi_apply i)
  refine meagre_of_dense_pullback h.continuous h.dense (pull_dense_inducing h)
    (MeasurableSet.baireMeasurableSet
      ((K.diff_code_borel mk).preimage ((m.comp measurable_fst).prodMk
        (m.comp (measurable_splice a))))) ?_
  have r := open_label_disagreements (X := fun i => ↥(G i))
    (fun i x => c i x.val) q
  apply ((masked_codes_meagre K mk fin ha).preimage_of_isOpenMap
    r.continuous r.isOpenMap).mono
  intro p hp
  change bitsDiff (fun i => c i (g p.1 i)) (fun i => c i (splice a (g p.1) (g p.2) i)) ∈
    K.sets at hp
  rw [label_diff c a (g p.1,g p.2)] at hp
  exact hp

theorem category_labels_readback [∀ i, Nonempty (X i)]
    (K : BitIdeal ℕ) (mk : K.Borel) (fin : K.ContainsFinite)
    (c : ∀ i, X i → Bool) (mc : ∀ i, Measurable (c i))
    (G : ∀ i, Set (X i)) (o : ∀ i, IsOpen (G i)) (d : ∀ i, Dense (G i))
    (q : ∀ i, IsOpenQuotientMap (fun x : G i => c i x.val)) (a : Set ℕ) :
    (∀ᶠ p in residual (Pair X), bitsDiff (fun i => c i (p.1 i))
      (fun i => c i (splice a p.1 p.2 i)) ∈ K.sets) ↔ a ∈ K.sets := by
  constructor
  · intro h
    by_contra ha
    exact not_isMeagre_of_mem_residual h (category_label_failure K mk fin c mc G o d q ha)
  · intro ha
    refine Eventually.of_forall fun p => ?_
    rw [label_diff]
    exact K.mono_mem inter_subset_right ha

/-- Category realization for arbitrary nontrivial Polish factors. -/
theorem category_realization (X : ℕ → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, Nontrivial (X i)] (K : BitIdeal ℕ) (mk : K.Borel) (fin : K.ContainsFinite) :
    ∃ c : ∀ i, X i → Bool, (∀ i, Measurable (c i)) ∧ ∀ a : Set ℕ,
      (∀ᶠ p in residual (Pair X), bitsDiff (fun i => c i (p.1 i))
        (fun i => c i (splice a p.1 p.2 i)) ∈ K.sets) ↔ a ∈ K.sets := by
  choose c mc G o d q using fun i => category_bit_label (X i)
  exact ⟨c,mc,category_labels_readback K mk fin c mc G o d q⟩

/-- On the fair Cantor space the observation is literally the identity. -/
theorem category_identity_readback (K : BitIdeal ℕ) (mk : K.Borel) (fin : K.ContainsFinite)
    (a : Set ℕ) :
    (∀ᶠ p in residual CantorPair, bitsDiff p.1 (splice a p.1 p.2) ∈ K.sets) ↔ a ∈ K.sets := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  have q : IsOpenQuotientMap (fun x : (univ : Set Bool) => x.val) :=
    ⟨fun x => ⟨⟨x,trivial⟩,rfl⟩,continuous_subtype_val,fun _ _ => isOpen_discrete _⟩
  exact category_labels_readback (X := fun _ => Bool) K mk fin (fun _ => id)
    (fun _ => measurable_id) (fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => dense_univ) (fun _ => q) a

#print axioms category_bit_label
#print axioms open_label_disagreements
#print axioms category_label_failure
#print axioms category_labels_readback
#print axioms category_realization
#print axioms category_identity_readback

end InvariantsUniversality.Resampling
