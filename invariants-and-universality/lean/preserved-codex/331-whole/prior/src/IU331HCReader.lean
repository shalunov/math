module

public import IU331HostTransfer

/-!
# Universal colors, §3.3.1, ce:thm:palette

Fixed quotient reader on the host's actual bounded-rank pure HC codes.
The ZFC join below keeps the independent §3.1.1 input explicit.
-/

@[expose] public section

namespace InvariantsUniversality.Universal
open InvariantsUniversality.Palette InvariantsUniversality.Layer Set

section
variable {n : ℕ} {β : Ordinal.{0}}

/-- The actual action on positions transports every intersection of columns. -/
theorem closedShape_perm {W : Type*} (x : Fin n → Set W) (σ : Equiv.Perm (Fin n))
    (s : Set (Fin n)) :
    s ∈ closedShape (x ∘ σ.symm) ↔ σ ⁻¹' s ∈ closedShape x := by
  simp only [closedShape, Set.mem_ofPred_eq]
  refine or_congr (σ.surjective.preimage_injective.eq_iff (b := ∅)).symm ?_
  refine exists_congr fun D => ?_
  have h : σ ⁻¹' {i | ∀ r ∈ D, i ∈ column (x ∘ σ.symm) r} =
      {i | ∀ r ∈ D, i ∈ column x r} := by
    ext i
    simp [column]
  rw [← h, σ.surjective.preimage_injective.eq_iff]

theorem readout_perm (x : Fin n → V) (σ : Equiv.Perm (Fin n)) :
    readout β (x ∘ σ.symm) = σ • readout β x := by
  have cs (ξ : Ordinal.{0}) :
      (∀ i j, slice (x ∘ σ.symm) ξ i = slice (x ∘ σ.symm) ξ j) ↔
      ∀ i j, slice x ξ i = slice x ξ j := by
    refine ⟨fun h i j => ?_, fun h i j => h _ _⟩
    simpa [slice] using h (σ i) (σ j)
  have inj (ξ : Ordinal.{0}) : Function.Injective (slice (x ∘ σ.symm) ξ) ↔
      Function.Injective (slice x ξ) := by
    refine ⟨fun h i j he => σ.injective (h ?_), fun h => h.comp σ.symm.injective⟩
    simpa [slice] using he
  refine Subtype.ext (Set.ext fun s => ?_)
  change s ∈ (readout β (x ∘ σ.symm)).val ↔ σ ⁻¹' s ∈ (readout β x).val
  simp only [mem_readout_iff, cs, inj]
  exact forall_congr' fun ξ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => closedShape_perm (slice x ξ.val) σ s

theorem below_least {x : Fin n → V} {ξ : Iio β} (h : IsLeast (differing β x) ξ) :
    ∀ η : Iio β, η < ξ → ∀ i j, slice x η.val i = slice x η.val j :=
  fun _ he => Classical.byContradiction fun hd => (not_le_of_gt he) (h.2 hd)

end

section
variable {R Y : Type*} [MeasurableSpace R] (H : Host R Y) {n : ℕ}

noncomputable def hcColor (z : Fin n ↪ Y) : Color n :=
  readout H.β (roots H z)

/-- The surjective inverse in H.value disappears before any Borel test. -/
theorem hcColor_rep (z : Fin n ↪ Y) (p : Fin n → R) (e : ∀ i, z i = H.π (p i)) :
    hcColor H z = codeColor (H.hc ∘ p) :=
  codeColor_invariant (a := H.value ∘ z) fun i => by
    simp only [Function.comp_apply, e, H.rep]

theorem hcColor_fiber (a : Color n) :
    fiber H.π (hcColor H) a =
    {p : Fin n → R | Function.Injective (H.π ∘ p) ∧ codeColor (H.hc ∘ p) = a} := by
  ext p
  constructor
  · rintro ⟨z, e, hz⟩
    exact ⟨fun i j h => z.injective ((e i).trans (h.trans (e j).symm)),
      (hcColor_rep H z p e).symm.trans hz⟩
  · rintro ⟨hi, ha⟩
    exact ⟨⟨_, hi⟩, fun _ => rfl, (hcColor_rep H _ p (fun _ => rfl)).trans ha⟩

theorem hcColor_borel (a : Color n) : MeasurableSet (fiber H.π (hcColor H) a) := by
  let : Countable (Iio H.β) := H.bound
  rw [hcColor_fiber]
  refine MeasurableSet.inter ?_ ?_
  · change MeasurableSet {p : Fin n → R | ∀ i j, H.π (p i) = H.π (p j) → i = j}
    simp only [H.quot]
    refine mAll fun i => mAll fun j => MeasurableSet.imp ?_ (.const _)
    have hm : Measurable (fun p : Fin n → R => (p i, p j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact H.eqBorel.preimage hm
  · simp only [Subtype.ext_iff, Set.ext_iff]
    exact mAll fun s => (codeColor_pointwise (c := fun p : Fin n → R => H.hc ∘ p)
      (fun i => H.hcBorel.comp (measurable_pi_apply i)) s).iff (.const _)

/-- Fixed before a copy, arity or family of tests is chosen. -/
noncomputable def hcReader : Reader H where
  read _ := hcColor H
  borel _ := hcColor_borel H
  perm _ σ z := readout_perm (roots H z) σ
  first _ _ h hi := readout_of_first h.1 (below_least h) hi
  fallback := by
    rintro n z (rfl | ⟨ξ, h, hi⟩)
    · exact readout_unary H.β (roots H z)
    · exact readout_of_repetition h.1 (below_least h) hi

/-- On a distinct tuple of length at least two the reader always stops.
Some node occurs at the stopping rank, even when the color falls back. -/
theorem hc_stop (hn : 2 ≤ n) (z : Fin n ↪ Y) :
    ∃ ξ : Iio H.β, IsLeast (differing H.β (roots H z)) ξ ∧
      (∃ i, (slice (roots H z) ξ.val i).Nonempty) ∧
      let s := slice (roots H z) ξ.val
      (Function.Injective s → (hcColor H z).val = closedShape s) ∧
      (¬ Function.Injective s → (hcColor H z).val = univ) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ne : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  obtain ⟨ξ, h⟩ := first_difference (x := H.value ∘ z)
    ⟨i, j, H.inj.ne (z.injective.ne ne)⟩
  refine ⟨ξ, h, ?_, (hcReader H).first z ξ h,
    fun hi => (hcReader H).fallback z (.inr ⟨ξ, h, hi⟩)⟩
  by_contra he
  have empty (k) : slice (roots H z) ξ.val k = ∅ :=
    not_nonempty_iff_eq_empty.mp fun hk => he ⟨k, hk⟩
  exact h.1 fun a b => (empty a).trans (empty b).symm

end

/-! ## Projection of the independent §3.1.1 input (lines 54–71)

Only one unary list is prescribed, so every occurrence in the intersection
defining its support is a unary occurrence in that list. No host occurs here.
-/

def supportOf (g : Xhat → Xhat) (w : C) : Set C :=
  {r | ∀ S, w ∈ (g S).val → r ∈ S.val}

def labels (g : Xhat → Xhat) (F : Finset C) : Set C :=
  {w | (∃ S, w ∈ (g S).val) ∧ supportOf g w = (F : Set C)}

def UnarySupport (g : Xhat → Xhat) : Prop :=
  (∀ w, (∃ S, w ∈ (g S).val) →
    (supportOf g w).Finite ∧ ∀ S T : Xhat,
      (∀ r ∈ supportOf g w, r ∈ S.val ↔ r ∈ T.val) →
      (w ∈ (g S).val ↔ w ∈ (g T).val)) ∧
  ((∃ S T, g S ≠ g T) → ∀ F, (labels g F).Infinite)

/-- Natural-valued ordinal tests and one padded unary list on the same copy.
This states the needed independent fragment, with no assumed block decomposition. -/
def UnaryProjection : Prop :=
  ∀ (I : Type) [Countable I] (k : I → ℕ), (∀ i, 0 < k i) →
    ∀ (f : ∀ i, Tuple (k i) → ℕ), (∀ i a, MeasurableSet (fiber asX (f i) a)) →
    ∀ (g : X → Xhat) (L : Enum → ListCode), Measurable L →
    (∀ p, listed (L p) = (g (asX p)).val) →
    ∃ (e : Xhat ↪ X) (l : ListCode → ListCode), Measurable l ∧
      (∀ p, listed (l p) = (e (asHat p)).val) ∧
      (∀ n, 0 < n → ∀ z : Fin n → Xhat,
        shape (fun i => e (z i)) = closedShape (fun i => (z i).val)) ∧
      (∀ i (z t : Fin (k i) ↪ Xhat),
        closedShape (fun j => (z j).val) = closedShape (fun j => (t j).val) →
        f i (z.trans e) = f i (t.trans e)) ∧ UnarySupport (g ∘ e)

def blocksOfSupport {g : X → Xhat} {e : Xhat ↪ X} (h : UnarySupport (g ∘ e)) :
    Blocks (fun S => (g S).val) e where
  block := labels (g ∘ e)
  disjoint := by
    intro F G ne
    exact disjoint_left.mpr fun _ hf hg =>
      ne (Finset.coe_injective (hf.2.symm.trans hg.2))
  occurs := by
    intro S w
    constructor
    · intro hw
      have ho : ∃ T, w ∈ (g (e T)).val := ⟨S, hw⟩
      have hf := (h.1 w ho).1
      refine ⟨hf.toFinset, ?_, ho, hf.coe_toFinset.symm⟩
      rw [hf.coe_toFinset]
      exact fun _ hr => hr S hw
    · rintro ⟨F, hs, ⟨T, ht⟩, he⟩
      apply ((h.1 w ⟨T, ht⟩).2 T S ?_).mp ht
      intro r hr
      exact iff_of_true (hr T ht) (hs (he ▸ hr))
  rich := by
    rintro ⟨S, T, ne⟩ F
    exact (h.2 ⟨S, T, fun eq => ne (congrArg Subtype.val eq)⟩ F).nonempty

section
universe w

/-- Encode each separate countable range in the naturals. Empty fibers at
unused codes remain Borel. -/
theorem natTest (c : Test.{0,0,w} asX) :
    ∃ f : Tuple c.n → ℕ, (∀ a, MeasurableSet (fiber asX f a)) ∧
      ∀ z t, f z = f t → c.eval z = c.eval t := by
  let : Countable (range c.eval) := c.count
  obtain ⟨u, hu⟩ := Countable.exists_injective_nat (range c.eval)
  let v (z : Tuple c.n) : range c.eval := ⟨_, mem_range_self z⟩
  refine ⟨u ∘ v, ?_, fun z t h => congrArg Subtype.val (hu h)⟩
  intro a
  have eq : fiber asX (u ∘ v) a =
      {p | ∃ b : range c.eval, u b = a ∧ p ∈ fiber asX c.eval b.val} := by
    ext p
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨v z, he, z, hz, rfl⟩
    · rintro ⟨b, hb, z, hz, he⟩
      exact ⟨z, hz, (congrArg u (show v z = b from Subtype.ext he)).trans hb⟩
  rw [eq]
  exact mEx fun b => (MeasurableSet.const (u b = a)).inter (c.borel b.val)

/-- The lift is filled with its actual proof of infinite range, including
at the empty input. Decoding does not require a second thinning. -/
theorem oneCopy_of_unary (producer : UnaryProjection) : OneCopy.{w} := by
  intro I _ c g hc hm
  obtain ⟨L, hL, hL'⟩ := hm
  choose f hf using fun i => natTest (c i)
  let G (x : X) : Xhat := ⟨g x, hc x⟩
  obtain ⟨e, l, ml, hl, shapeEq, stable, sup⟩ := producer I (fun i => (c i).n)
    (fun i => (c i).pos) f (fun i => (hf i).1) G L hL hL'
  have inf (p) : (listed (l p)).Infinite := by
    rw [hl]
    exact (e (asHat p)).property.2
  let d : Thin := ⟨e, fun p => ⟨l p, inf p⟩, ml.subtype_mk, fun p => Subtype.ext (hl p), shapeEq⟩
  exact ⟨d, fun i z t h => (hf i).2 _ _ (stable i z t h), ⟨blocksOfSupport sup⟩⟩

/-- ZFC join conditional only on the independent printed unary projection.
The HC reader itself has no producer or copy argument. -/
theorem hc_zfc {R Y : Type*} [MeasurableSpace R] (H : Host R Y)
    (producer : UnaryProjection) (hostCopy : Copy H.π) :
    let r := hcReader H
    (∀ n, 0 < n → Function.Surjective (r.read n) ∧
      Function.Surjective (descend (r.read n)) ∧
      (∀ A, MeasurableSet (fiber H.π (r.read n) A)) ∧
      (∀ o, MeasurableSet (fiber H.π (fun z : Fin n ↪ Y =>
        descend (r.read n) (Set.powersetCard.ofFinEmb n Y z)) o)) ∧
      (∀ σ z, r.read n (reindex σ z) = σ • r.read n z)) ∧
    (∀ J : Copy H.π, Realizes r J) ∧
    ∀ (J : Copy H.π) {I D : Type*} [Countable I] [Countable D]
        (c : I → Test.{_,_,w} H.π) (u : D → UTest.{_,_,w} H.π),
      ∃ K : Copy H.π, Further J K ∧ Aligned r K ∧ Realizes r J ∧ Factors r K c u :=
  universal_zfc (oneCopy_of_unary.{w} producer) (hcReader H) hostCopy

end

end InvariantsUniversality.Universal
