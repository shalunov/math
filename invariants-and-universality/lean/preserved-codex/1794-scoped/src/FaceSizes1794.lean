import ExactTransfer1631
import FaceTest1794
import FacePower1794

/-! §17.9.4. Sizes of the fixed ground domains in the Boolean extension.
The upper bound refers to the checked ordinal θ, which may lose cardinality. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name EastonBV.SetFormula
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ θ : Cardinal.{u}}

/-- Use exactly the same ordinal keys as the array semantics in §16.3.1. -/
def checkedCarrier (B : Type u) [CompleteBooleanAlgebra B] (A : Type u) : Name B :=
  check (EastonGround.ProofRoster A Raw.label)

theorem checkedCarrier_mem (A : Type u) (y : Name B) :
    mem y (checkedCarrier B A) = ⨆ i : A, beq y (check (Raw.label i)) :=
  range_mem (fun i : A => check (Raw.label i)) y

theorem checkedCarrier_small {A : Type u} [Nonempty A] (ht : ℵ₀ ≤ θ) (ha : #A ≤ θ) :
    Raw.smallValue (checkedCarrier B A) θ = ⊤ := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (ha.trans_eq (mk_ord_toType θ).symm)
  let f := Function.invFun e
  let L (i : Color θ) : Name B := check (Raw.label (f i))
  have eq (y : Name B) : mem y (checkedCarrier B A) = mem y (namedFamilyValues L) := by
    rw [checkedCarrier_mem, range_mem]
    refine le_antisymm (iSup_le fun a => le_iSup_of_le (e a) ?_)
      (iSup_le fun i => le_iSup_of_le (f i) le_rfl)
    unfold L
    rw [show f (e a) = a from Function.leftInverse_invFun e.injective a]
  unfold Raw.smallValue bankFunctionTruth bankCoverageTruth
  simp only [eq]
  exact range_small L (zeroColor ht)

/-- The public functional graph test without the nonemptiness conjunct,
so it also applies to empty axes and empty products of points. -/
def checkedBound (B : Type u) [CompleteBooleanAlgebra B] (θ : Cardinal.{u}) (A : Type u) : Prop :=
  Power.onto (checkedCarrier B A) (check (ordPreset θ.ord)) = ⊤

theorem checkedBound_of_le {A : Type u} (ht : ℵ₀ ≤ θ) (ha : #A ≤ θ) :
    checkedBound B θ A := by
  classical
  rcases isEmpty_or_nonempty A with hem | hne
  · have empty_mem (x : Name B) : mem x (checkedCarrier B A) = ⊥ := by
      rw [checkedCarrier_mem]
      exact iSup_eq_bot.mpr fun a => isEmptyElim a
    unfold checkedBound Power.onto bankFunctionTruth bankCoverageTruth
    simp only [empty_mem, bot_himp]
    refine top_unique (le_iSup_of_le (checkedCarrier B A) (le_inf ?_ (le_iInf fun _ => le_top)))
    exact le_iInf fun _ => le_himp_iff.mpr (le_iInf fun _ => le_top)
  · exact top_unique ((checkedCarrier_small (B := B) ht ha).ge.trans inf_le_right)

theorem noSurjection (h : IU1631.Result B κ) (hlt : θ < κ) :
    Power.onto (check (ordPreset κ.ord) : Name B) (check (ordPreset θ.ord)) = ⊥ := by
  classical
  let J : Name B := check (ordPreset θ.ord)
  let K : Name B := check (ordPreset κ.ord)
  have hmem : mem J K = ⊤ := by
    rw [show J = check (ordPreset θ.ord) from rfl, show K = check (ordPreset κ.ord) from rfl,
      check_mem_exact, ite_eq_left (ordPreset_mem_of_lt (ord_lt_ord.mpr hlt))]
  have v : mem J K ⊓ Power.onto K J ≤ (cardinalCollapseTruth κ : B) :=
    le_iSup (fun x => mem x K ⊓ Power.onto K x) J
  rw [hmem, top_inf_eq] at v
  exact bot_unique (v.trans (h.cardinals κ le_rfl).le)

variable {I : Type u} {X : I → Type u}

structure FaceSizes (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u})
    {I : Type u} (X : I → Type u) : Prop where
  preserved : (cardinalCollapseTruth κ : B) = ⊥
  subset : sub (check (ordPreset θ.ord) : Name B) (check (ordPreset κ.ord)) = ⊤
  strict : Power.onto (check (ordPreset κ.ord) : Name B) (check (ordPreset θ.ord)) = ⊥
  axes : ∀ i, checkedBound B θ (X i)
  tuples : checkedBound B θ (Tuple X)
  faces : ∀ i, checkedBound B θ (Face X i)
  tagged : checkedBound B θ (TaggedFace X)

theorem tuple_bound [Finite I] (ht : ℵ₀ ≤ θ) (hx : ∀ i, #(X i) ≤ θ) : #(Tuple X) ≤ θ := by
  rw [Tuple, mk_pi]
  exact (Cardinal.prod_le_prod _ (fun _ => θ) hx).trans
    ((Cardinal.prod_const' I θ).trans_le (Cardinal.pow_le ht (lt_aleph0_iff_finite.mpr inferInstance)))

theorem faceSizes [Finite I] (h : IU1631.Result B κ) (ht : ℵ₀ ≤ θ) (hlt : θ < κ)
    (hx : ∀ i, #(X i) ≤ θ) : FaceSizes B κ θ X := by
  have hf (i : I) : #(Face X i) ≤ θ :=
    tuple_bound (X := fun j : {j : I // j ≠ i} => X j.val) ht (fun j => hx j.val)
  refine ⟨h.cardinals κ le_rfl, checkedOrdinal_sub_of_le (ord_le_ord.mpr hlt.le),
    noSurjection h hlt, fun i => checkedBound_of_le ht (hx i),
    checkedBound_of_le ht (tuple_bound ht hx), fun i => checkedBound_of_le ht (hf i),
    checkedBound_of_le ht ?_⟩
  rw [TaggedFace, mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => θ) hf).trans ?_
  rw [Cardinal.sum_const']
  have hi : #I < ℵ₀ := lt_aleph0_iff_finite.mpr inferInstance
  exact (mul_le_mul' (hi.le.trans ht) le_rfl).trans_eq (Cardinal.mul_eq_self ht)

end IU1794
end

#print axioms IU1794.checkedCarrier_mem
#print axioms IU1794.checkedCarrier_small
#print axioms IU1794.checkedBound_of_le
#print axioms IU1794.noSurjection
#print axioms IU1794.tuple_bound
#print axioms IU1794.faceSizes
