import IU234PlacementJoin

/-! Actual level-three decomposition and meagerness on clipped Cantor slices. -/
open Set Filter Topology Function
open InvariantsUniversality.PrimeExtension InvariantsUniversality.Resampling
open scoped Classical
noncomputable section
namespace IU234.Direct

private theorem smallRank {n : ℕ} {a : Ordinal.{0}} (h : a < ↑(n+1 : ℕ)) : a ≤ n :=
  Order.lt_succ_iff.mp (by rw [Order.succ_eq_add_one]; simpa using h)

theorem piTwo {A : Set Tape} (h : PrimeSigma 2 A) : IsGδ Aᶜ := by
  cases h with
  | openSet _ _ op => exact op.isClosed_compl.isGδ
  | countableUnion _ b S _ lt hs =>
    rw [compl_iUnion]
    simp only [compl_compl]
    apply IsGδ.iInter
    intro i
    have lo : b i ≤ 1 := by
      simpa using smallRank (n := 1) (a := b i) (by simpa using lt i)
    exact (PrimeSigma.rankOne.mp ((hs i).mono lo)).isGδ

theorem sigmaThree {A : Set Tape} (h : HasRank .sigma 3 A) :
    ∃ G : ℕ → Set Tape, (∀ k, IsGδ (G k)) ∧ A = ⋃ k, G k := by
  change PrimeSigma 3 A at h
  cases h with
  | openSet _ S op => exact ⟨fun _ => A,fun _ => op.isGδ,(iUnion_const _).symm⟩
  | countableUnion _ b S _ lt hs =>
    refine ⟨fun k => (S k)ᶜ,fun k => piTwo ((hs k).mono ?_),rfl⟩
    simpa using smallRank (n := 2) (a := b k) (by simpa using lt k)

theorem thin {A : Set Tape} (h : IsGδ A) (m : IsMeagre A) : IsNowhereDense A := by
  have d : Dense (A ∪ (closure A)ᶜ) := by
    intro x
    by_cases e : x ∈ closure A
    · exact closure_mono subset_union_left e
    · exact subset_closure (Or.inr e)
  have r := residual_of_dense_Gδ (h.union isClosed_closure.isOpen_compl.isGδ) d
  have full : ∀ᶠ x in residual Tape, x ∉ closure A :=
    ((show ∀ᶠ x in residual Tape, x ∈ A ∪ (closure A)ᶜ from r).and
      (show ∀ᶠ x in residual Tape, x ∉ A from m)).mono
      fun _ hx => hx.1.resolve_left hx.2
  apply Set.not_nonempty_iff_eq_empty.mp
  intro ne
  obtain ⟨_,hx,hy⟩ := (dense_of_mem_residual full).inter_open_nonempty _ isOpen_interior ne
  exact hy (interior_subset hx)

def head (p : Tape) (m : ℕ) := bitsSupport p ∩ Iio m

def clip (p : Tape) (m : ℕ) (S : Set ℕ) (z : S → Bool) : Tape :=
  mix m p (maskExtend S z)

theorem clip_cont (p : Tape) (m : ℕ) (S : Set ℕ) : Continuous (clip p m S) := by
  apply continuous_pi
  intro i
  by_cases hi : i < m
  · simp only [clip,mix,ite_eq_left hi]
    exact continuous_const
  · simp only [clip,mix,ite_eq_right hi,maskExtend]
    by_cases a : i ∈ S
    · simp only [dite_eq_left a]
      exact continuous_apply _
    · simp only [dite_eq_right a]
      exact continuous_const

theorem support_clip (p : Tape) (m : ℕ) {S : Set ℕ} (hs : S ⊆ Ici m) (z : S → Bool) :
    bitsSupport (clip p m S z) = head p m ∪ bitsSupport (maskExtend S z) := by
  ext i
  by_cases e : i < m
  · have hi : i ∉ S := fun h => (not_le.mpr e) (hs h)
    simp [clip,mix,head,bitsSupport,e,maskExtend,hi]
  · simp [clip,mix,head,bitsSupport,e]

theorem prefix_irrelevant (K : BitIdeal ℕ) (fin : K.ContainsFinite)
    (p : Tape) (m : ℕ) {S : Set ℕ} (hs : S ⊆ Ici m) :
    clip p m S ⁻¹' K.codes = maskExtend S ⁻¹' K.codes := by
  ext z
  change bitsSupport (clip p m S z) ∈ K.sets ↔ bitsSupport (maskExtend S z) ∈ K.sets
  rw [support_clip p m hs]
  exact ⟨fun h => K.mono_mem subset_union_right h, fun h => K.union_mem
    (fin _ ((finite_Iio m).subset inter_subset_right)) h⟩

def enumTail {S : Set ℕ} (h : S.Infinite) : ℕ ≃ S :=
  let := h.to_subtype
  let := (Set.to_countable S).toEncodable
  let := Denumerable.ofEncodableOfInfinite S
  (Denumerable.eqv S).symm

def reindex {S : Set ℕ} (e : ℕ ≃ S) : Tape ≃ₜ (S → Bool) where
  toFun z i := z (e.symm i)
  invFun z i := z (e i)
  left_inv z := by funext i; simp
  right_inv z := by funext i; simp
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

/-- restricted_codes_meagre derives the result for the mask via finite-change
zero-one, flipping the bits on the mask, and the Baire theorem. Transfer
across the real enumeration homeomorphism after removing the finite prefix. -/
theorem slice_meagre (K : BitIdeal ℕ) (mk : K.Borel) (fin : K.ContainsFinite)
    (p : Tape) (m : ℕ) {S : Set ℕ} (hs : S ⊆ Ici m) (pos : S ∉ K.sets) (e : ℕ ≃ S) :
    IsMeagre ((clip p m S ∘ reindex e) ⁻¹' K.codes) := by
  rw [preimage_comp, prefix_irrelevant K fin p m hs]
  have small := restricted_codes_meagre K mk fin pos
  exact (tendsto_residual_of_isOpenMap (reindex e).continuous (reindex e).isOpenMap).eventually
    (show ∀ᶠ z in residual (S → Bool), z ∉ maskExtend S ⁻¹' K.codes from small)

end IU234.Direct
